CXX ?= clang++
CXXFLAGS ?= -O3 -std=c++20

all: c1_blr_exact_census c5_zhang_q53_5speed_and_3speed_blr c7_zhang_q52_deep_hunt c9_n8_past320_and_n21

c1_blr_exact_census: c1_blr_exact_census.cpp
	$(CXX) $(CXXFLAGS) -o $@ $<

c5_zhang_q53_5speed_and_3speed_blr: c5_zhang_q53_5speed_and_3speed_blr.cpp
	$(CXX) $(CXXFLAGS) -o $@ $<

c7_zhang_q52_deep_hunt: c7_zhang_q52_deep_hunt.cpp
	$(CXX) $(CXXFLAGS) -o $@ $<

c9_n8_past320_and_n21: c9_n8_past320_and_n21.cpp
	$(CXX) $(CXXFLAGS) -o $@ $<

clean:
	rm -f c1_blr_exact_census c5_zhang_q53_5speed_and_3speed_blr c7_zhang_q52_deep_hunt c9_n8_past320_and_n21
