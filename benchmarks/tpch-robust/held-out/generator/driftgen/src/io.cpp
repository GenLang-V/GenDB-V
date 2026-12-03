#include "io.h"

#include <fcntl.h>
#include <openssl/evp.h>
#include <sys/mman.h>
#include <sys/stat.h>
#include <unistd.h>

#include <cerrno>
#include <cstring>
#include <stdexcept>

namespace drift {

namespace {

std::string hex(const unsigned char* d, unsigned n) {
    static const char* digits = "0123456789abcdef";
    std::string s(2 * n, '0');
    for (unsigned i = 0; i < n; ++i) {
        s[2 * i] = digits[d[i] >> 4];
        s[2 * i + 1] = digits[d[i] & 15];
    }
    return s;
}

class Sha256 {
public:
    Sha256() : ctx_(EVP_MD_CTX_new()) {
        if (!ctx_ || EVP_DigestInit_ex(ctx_, EVP_sha256(), nullptr) != 1) throw std::runtime_error("SHA-256 init failed");
    }
    ~Sha256() { EVP_MD_CTX_free(ctx_); }
    void update(const void* p, size_t n) {
        if (EVP_DigestUpdate(ctx_, p, n) != 1) throw std::runtime_error("SHA-256 update failed");
    }
    std::string hex_digest() {
        unsigned char d[EVP_MAX_MD_SIZE];
        unsigned n = 0;
        EVP_DigestFinal_ex(ctx_, d, &n);
        return hex(d, n);
    }

private:
    EVP_MD_CTX* ctx_;
};

}  // namespace

InputFile::InputFile(const std::string& path) : path_(path) {
    int fd = ::open(path.c_str(), O_RDONLY);
    if (fd < 0) throw std::runtime_error("cannot open " + path + ": " + std::strerror(errno));
    struct stat st {};
    if (fstat(fd, &st) != 0) throw std::runtime_error("cannot stat " + path);
    size_ = static_cast<size_t>(st.st_size);
    if (size_ > 0) {
        void* p = mmap(nullptr, size_, PROT_READ, MAP_PRIVATE, fd, 0);
        if (p == MAP_FAILED) throw std::runtime_error("cannot map " + path);
        madvise(p, size_, MADV_SEQUENTIAL);
        data_ = static_cast<const char*>(p);
    }
    ::close(fd);
    hasher_ = std::thread([this] {
        Sha256 sha;
        const size_t step = 1 << 22;
        for (size_t off = 0; off < size_; off += step) sha.update(data_ + off, std::min(step, size_ - off));
        digest_ = sha.hex_digest();
    });
}

InputFile::~InputFile() {
    if (hasher_.joinable()) hasher_.join();
    if (data_) munmap(const_cast<char*>(data_), size_);
}

std::string InputFile::sha256() {
    if (hasher_.joinable()) hasher_.join();
    return digest_;
}

OutputFile::OutputFile(const std::string& path) : path_(path) {
    fd_ = ::open(path.c_str(), O_WRONLY | O_CREAT | O_TRUNC, 0644);
    if (fd_ < 0) throw std::runtime_error("cannot create " + path + ": " + std::strerror(errno));
    writer_ = std::thread([this] { writer_loop(); });
}

OutputFile::~OutputFile() {
    if (writer_.joinable()) {
        {
            std::lock_guard<std::mutex> lock(mutex_);
            done_ = true;
        }
        cv_.notify_all();
        writer_.join();
    }
    if (fd_ >= 0) ::close(fd_);
}

void OutputFile::push(std::string&& buffer) {
    std::unique_lock<std::mutex> lock(mutex_);
    cv_.wait(lock, [this] { return queue_.size() < max_queued_ || !error_.empty(); });
    if (!error_.empty()) throw std::runtime_error(error_);
    queue_.push_back(std::move(buffer));
    cv_.notify_all();
}

void OutputFile::writer_loop() {
    Sha256 sha;
    for (;;) {
        std::string buf;
        {
            std::unique_lock<std::mutex> lock(mutex_);
            cv_.wait(lock, [this] { return !queue_.empty() || done_; });
            if (queue_.empty()) break;
            buf = std::move(queue_.front());
            queue_.pop_front();
        }
        cv_.notify_all();
        sha.update(buf.data(), buf.size());
        size_t off = 0;
        while (off < buf.size()) {
            ssize_t w = ::write(fd_, buf.data() + off, buf.size() - off);
            if (w < 0) {
                if (errno == EINTR) continue;
                std::lock_guard<std::mutex> lock(mutex_);
                error_ = "write failed on " + path_ + ": " + std::strerror(errno);
                cv_.notify_all();
                return;
            }
            off += static_cast<size_t>(w);
        }
        result_.bytes += buf.size();
    }
    result_.sha256 = sha.hex_digest();
}

OutputResult OutputFile::finish() {
    {
        std::lock_guard<std::mutex> lock(mutex_);
        done_ = true;
    }
    cv_.notify_all();
    writer_.join();
    if (!error_.empty()) throw std::runtime_error(error_);
    if (::close(fd_) != 0) throw std::runtime_error("close failed on " + path_);
    fd_ = -1;
    return result_;
}

void parallel_for(size_t n, int threads, size_t grain, const std::function<void(size_t, size_t)>& fn) {
    if (n == 0) return;
    if (grain == 0) grain = 1;
    std::atomic<size_t> next{0};
    std::mutex error_mutex;
    std::string error;
    auto worker = [&] {
        try {
            for (;;) {
                size_t begin = next.fetch_add(grain);
                if (begin >= n) break;
                fn(begin, std::min(n, begin + grain));
            }
        } catch (const std::exception& e) {
            std::lock_guard<std::mutex> lock(error_mutex);
            if (error.empty()) error = e.what();
            next = n;
        }
    };
    const int t = std::max(1, std::min<int>(threads, static_cast<int>((n + grain - 1) / grain)));
    std::vector<std::thread> pool;
    for (int i = 1; i < t; ++i) pool.emplace_back(worker);
    worker();
    for (auto& th : pool) th.join();
    if (!error.empty()) throw std::runtime_error(error);
}

size_t for_each_line(const InputFile& file, int threads, const std::function<void(size_t)>& prepare,
                     const std::function<void(size_t, const char*, size_t)>& fn) {
    const char* data = file.data();
    const size_t size = file.size();
    if (size == 0) {
        prepare(0);
        return 0;
    }
    if (data[size - 1] != '\n') throw std::runtime_error(file.path() + " does not end with a newline");
    // Chunk boundaries at line starts.
    const size_t nchunks = static_cast<size_t>(std::max(1, threads)) * 8;
    std::vector<size_t> starts{0};
    for (size_t c = 1; c < nchunks; ++c) {
        size_t pos = size * c / nchunks;
        if (pos <= starts.back()) continue;
        const void* nl = std::memchr(data + pos, '\n', size - pos);
        if (!nl) break;
        size_t next = static_cast<size_t>(static_cast<const char*>(nl) - data) + 1;
        if (next < size && next > starts.back()) starts.push_back(next);
    }
    starts.push_back(size);
    const size_t k = starts.size() - 1;
    std::vector<size_t> lines(k, 0);
    parallel_for(k, threads, 1, [&](size_t b, size_t e) {
        for (size_t c = b; c < e; ++c) {
            size_t count = 0;
            const char* p = data + starts[c];
            const char* end = data + starts[c + 1];
            while (p < end) {
                const void* nl = std::memchr(p, '\n', static_cast<size_t>(end - p));
                p = static_cast<const char*>(nl) + 1;
                ++count;
            }
            lines[c] = count;
        }
    });
    std::vector<size_t> first_row(k + 1, 0);
    for (size_t c = 0; c < k; ++c) first_row[c + 1] = first_row[c] + lines[c];
    prepare(first_row[k]);
    parallel_for(k, threads, 1, [&](size_t b, size_t e) {
        for (size_t c = b; c < e; ++c) {
            size_t row = first_row[c];
            const char* p = data + starts[c];
            const char* end = data + starts[c + 1];
            while (p < end) {
                const char* nl = static_cast<const char*>(std::memchr(p, '\n', static_cast<size_t>(end - p)));
                fn(row++, p, static_cast<size_t>(nl - p));
                p = nl + 1;
            }
        }
    });
    return first_row[k];
}

void write_rows(OutputFile& out, size_t n, int threads, size_t chunk, const std::function<void(size_t, std::string&)>& fmt) {
    if (chunk == 0) chunk = 1;
    const size_t nchunks = (n + chunk - 1) / chunk;
    const size_t wave = static_cast<size_t>(std::max(1, threads)) * 2;
    for (size_t first = 0; first < nchunks; first += wave) {
        const size_t count = std::min(wave, nchunks - first);
        std::vector<std::string> buffers(count);
        parallel_for(count, threads, 1, [&](size_t b, size_t e) {
            for (size_t c = b; c < e; ++c) {
                const size_t lo = (first + c) * chunk, hi = std::min(n, lo + chunk);
                std::string& buf = buffers[c];
                buf.reserve((hi - lo) * 160);
                for (size_t i = lo; i < hi; ++i) fmt(i, buf);
            }
        });
        for (auto& b : buffers) out.push(std::move(b));
    }
}

std::string sha256_file_hex(const std::string& path) {
    InputFile f(path);
    return f.sha256();
}

}  // namespace drift
