// Input and output of .tbl files.
// InputFile maps a file and hashes it (SHA-256) in a background thread while the parser reads the same pages:
// the hash is computed in the reading pass, with no extra scan of the disk.
// OutputFile writes buffers in order from a writer thread that hashes exactly the bytes it writes.
#pragma once
#include <atomic>
#include <condition_variable>
#include <cstdint>
#include <deque>
#include <functional>
#include <mutex>
#include <string>
#include <thread>
#include <vector>

namespace drift {

class InputFile {
public:
    explicit InputFile(const std::string& path);
    ~InputFile();
    InputFile(const InputFile&) = delete;
    InputFile& operator=(const InputFile&) = delete;

    const char* data() const { return data_; }
    size_t size() const { return size_; }
    const std::string& path() const { return path_; }
    std::string sha256();  // waits for the hashing thread

private:
    std::string path_;
    const char* data_ = nullptr;
    size_t size_ = 0;
    std::thread hasher_;
    std::string digest_;
};

struct OutputResult {
    std::string sha256;
    uint64_t bytes = 0;
};

class OutputFile {
public:
    explicit OutputFile(const std::string& path);
    ~OutputFile();
    OutputFile(const OutputFile&) = delete;
    OutputFile& operator=(const OutputFile&) = delete;

    void push(std::string&& buffer);  // blocks while too many buffers are queued
    OutputResult finish();

private:
    void writer_loop();
    std::string path_;
    int fd_ = -1;
    std::thread writer_;
    std::mutex mutex_;
    std::condition_variable cv_;
    std::deque<std::string> queue_;
    bool done_ = false;
    size_t max_queued_ = 256;
    OutputResult result_;
    std::string error_;
};

// Runs fn(begin, end) over [0, n) on `threads` threads (dynamic chunks of `grain` items).
void parallel_for(size_t n, int threads, size_t grain, const std::function<void(size_t, size_t)>& fn);

// Splits a mapped .tbl file into lines in parallel: counts the lines, calls prepare(count) once, then calls
// fn(row, line, length) for every line (without '\n'); rows are numbered in file order. Returns the line count.
// The file must end with '\n'.
size_t for_each_line(const InputFile& file, int threads, const std::function<void(size_t)>& prepare,
                     const std::function<void(size_t, const char*, size_t)>& fn);

// Formats rows [0, n) in parallel chunks of `chunk` rows and pushes the buffers to `out` in row order.
// fmt(i, buf) appends row i to buf.
void write_rows(OutputFile& out, size_t n, int threads, size_t chunk, const std::function<void(size_t, std::string&)>& fmt);

std::string sha256_file_hex(const std::string& path);  // used only for the generator's own binary

}  // namespace drift
