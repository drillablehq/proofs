CXX ?= g++
CXXFLAGS ?= -O3 -std=c++17 -fopenmp -Wall -Wextra
LDFLAGS ?= -lopenblas

.PHONY: all c1a c2 verify clean

all: c1a c2

c1a: c1a_fourier_samoilov_and_conj11_6.cpp
	$(CXX) $(CXXFLAGS) $< -o c1a_fourier $(LDFLAGS)

c2: c2_s14_633111_mod251.cpp
	$(CXX) $(CXXFLAGS) $< -o c2_s14 $(LDFLAGS)

verify:
	python3 -I -O -W error verify.py

clean:
	rm -f c1a_fourier c2_s14
