# Standalone C++ Exact Optimality Certifiers (L = 4..8)

These seven zero-dependency C++20 programs reproduce the five exact optimality theorems in PRF-007.

| Binary | Scope | Moduli Certified | Reference Wall Time (16-thread OpenMP) |
| :--- | :--- | :--- | ---: |
| `cert_L4_opt73` | Unrestricted `(3, 4)` QC-LDPC (`N_min = 73`) | `30` (`43..72` UNSAT, `73` SAT) | `2.16 s` |
| `cert_L5_opt151` | Unrestricted `(3, 5)` QC-LDPC (`N_min = 151`) | `78` (`73..150` UNSAT, `151` SAT) | `51.75 s` |
| `cert_L6_r1_opt247` | All-moduli rank-1 `(3, 6)` (`N_min = 247`) | `136` (`111..246` UNSAT, `247` SAT) | `1.35 s` |
| `cert_L7_r1_opt399` | All-moduli rank-1 `(3, 7)` (`N_min = 399`) | `242` (`157..398` UNSAT, `399` SAT) | `33.25 s` |
| `cert_L8_r1_primes_eis` | Eisenstein primes/composites `(3, 8)` | `32` Eisenstein primes (`211..618`) + `619` count | `14.1 s` |
| `cert_L8_r1_primes_all` | Non-Eisenstein primes `(3, 8)` rank-1 | `35` remaining primes (`211..618`) | `89.4 s` |
| `cert_L8_r1_composites` | Composite moduli `(3, 8)` rank-1 (Arm U + Z) | `341` composites (`211..618`) | `36.05 s` |

## Build

Single-threaded (works with stock Apple Clang or GCC):

```bash
make all
```

With OpenMP multithreading on Linux GCC:

```bash
make all CXX=g++ OMPFLAGS="-fopenmp"
```

With OpenMP on macOS (Homebrew `libomp`):

```bash
make all OMPFLAGS="-Xpreprocessor -fopenmp -I$(brew --prefix libomp)/include -L$(brew --prefix libomp)/lib -lomp"
```

## Notes

- These C++ certifiers establish the computational UNSAT lower bounds for `L = 4..8`.
- The upper-bound shift-matrix witnesses for all 33 rows `L = 4..36` are formally kernel-proved in `../QCLDPCGirth12.lean`.
- Run `make clean` to remove compiled binaries before committing.
