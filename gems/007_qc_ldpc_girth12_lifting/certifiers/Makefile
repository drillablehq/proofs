CXX ?= clang++
CXXFLAGS ?= -O3 -std=c++20 -Wall -Wextra -Wno-unknown-pragmas
OMPFLAGS ?=

TARGETS := \
	cert_L4_opt73 \
	cert_L5_opt151 \
	cert_L6_r1_opt247 \
	cert_L7_r1_opt399 \
	cert_L8_r1_primes_eis \
	cert_L8_r1_primes_all \
	cert_L8_r1_composites

.PHONY: all clean

all: $(TARGETS)

%: %.cpp
	$(CXX) $(CXXFLAGS) $(OMPFLAGS) $< -o $@

clean:
	rm -f $(TARGETS)
