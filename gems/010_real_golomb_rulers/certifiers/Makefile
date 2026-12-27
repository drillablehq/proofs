CXX ?= c++
CXXFLAGS ?= -O3 -std=c++17 -Wall -Wextra

all: rgr_bnb_bench rgr_ablation

rgr_bnb_bench: rgr_bnb_bench.cpp
	$(CXX) $(CXXFLAGS) -o $@ $<

rgr_ablation: rgr_ablation.cpp
	$(CXX) $(CXXFLAGS) -o $@ $<

clean:
	rm -f rgr_bnb_bench rgr_ablation

.PHONY: all clean
