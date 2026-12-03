# driftgen: C++17, OpenSSL libcrypto for SHA-256. Build: make -C generator/driftgen
CXX ?= g++
CXXFLAGS ?= -O2 -std=c++17 -Wall -Wextra -pthread
LDLIBS = -lcrypto -pthread
SRC = src/main.cpp src/read.cpp src/steps.cpp src/write.cpp src/stats.cpp src/io.cpp
HDR = $(wildcard src/*.h)

driftgen: $(SRC) $(HDR)
	$(CXX) $(CXXFLAGS) -o $@ $(SRC) $(LDLIBS)

clean:
	rm -f driftgen
