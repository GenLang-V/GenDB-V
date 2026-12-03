# rf8apply: C++17, uses driftgen's io.cpp (mapped input and hashed output). Build: make -C generator/rf8apply
CXX ?= g++
CXXFLAGS ?= -O2 -std=c++17 -Wall -Wextra -pthread

rf8apply: rf8apply.cpp ../driftgen/src/io.cpp ../driftgen/src/io.h ../driftgen/src/json.h
	$(CXX) $(CXXFLAGS) -o $@ rf8apply.cpp ../driftgen/src/io.cpp -lcrypto -pthread

clean:
	rm -f rf8apply
