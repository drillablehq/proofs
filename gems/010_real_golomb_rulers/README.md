# Real Golomb Rulers: Chamber Geometry, Exponential Denominators, and Quadratic Non-Integral Optima (PRF-010)

**Attribution:** Drillable (AI-Assisted Research Report)
**Status:** Verified in Lean 4.34.0 (`Init`-only, 150 theorems) and zero-float Python 3.12

## 1. Plain-Language Summary

A real `1`-separated Golomb ruler with `n` marks is an increasing sequence `0 = x_1 < x_2 < ... < x_n = L`.
All pairwise differences `x_j - x_i` must be at least `1` and separated from one another by at least `1`.
Fixing the total order of all pairwise differences partitions the feasible set into finitely many polyhedral chambers.

This package studies polyhedral chamber optima of real Golomb rulers, building on Notik (`arXiv:2611.22656v3`, Zenodo v5 `doi:10.5281/zenodo.24918955`), Eriksson (`doi:10.5281/zenodo.24731584`), Lu (`doi:10.5281/zenodo.24854542`), and Nathanson (`arXiv:2608.07416`).
We do not claim a counterexample to the global equality `G_R(n) = G_Z(n)`.
Instead, we prove exact structural results backed by Lean 4.34.0 kernel proofs and zero-float rational certificates.
First, erratum v1.1 (2026-12-27) corrects our earlier `n >= 8` claim: unique chamber optima with strictly fractional length `L not in Z` exist iff `n >= 7`.
Notik's `n = 7` witness has length `105/2`.
Our `P_8^(3)` family (`L = 154/3`) proves exact denominator `3` for all `n >= 8`.
Second, maximum reduced length denominators grow exponentially (`q_max(n) >= 7^floor((n - 4) / 11)`), and every `2^a 3^b 5^c 7^d` occurs exactly, answering parts of Eriksson Section 7 Q2 and Q3.
Third, non-integral chamber optima persist at quadratic length with `limsup L_nonint(n) / G_Z(n) <= 2`.

**Erratum v1.1 (2026-12-27):** Following peer review by Esther Notik, this revision corrects the fractional-length threshold from `n >= 8` to `n >= 7`.
It also adds verified checking of her `105/2` witness (`doi:10.5281/zenodo.24918955`).
We credit Eriksson (`doi:10.5281/zenodo.24731584`, Theorem 1.4(a) doubling) and Lu (`doi:10.5281/zenodo.24854542`, Theorem 5.4 Lean 4 `n >= 7` existence).
`RealGolombChamberGeometry.lean` is unchanged; `cor1_2_all_n_ge_8` proves sufficiency for all `n >= 8` only.

## 2. Headline Results and Verification Boundary

| Theorem or Artifact | Main Statement | Verification Layer |
| :--- | :--- | :--- |
| Theorem 1 and Corollaries 1.1 and 1.2 | Doubling `x_n -> 2 L_n + 1` (prior: Eriksson Thm 1.4(a)); non-integral optima for all `n >= 7` (prior: Lu Thm 5.4); unique chamber optima with fractional length `L not in Z` iff `n >= 7` (`105/2` at `n = 7`); exact denominator `3` for all `n >= 8` via `P_8^(3)` (`L = 154/3`, new) | Lean 4.34.0 over `Q` (`thm1_doubling_uniqueOpt`, `cor1_1_all_n_ge_7`, `cor1_2_all_n_ge_8`, `p7_uniqueOpt`, `p8_q3_uniqueOpt`, `p8_q2_uniqueOpt`) + `verify.py` check of Notik `105/2` + Notik `n <= 6` table + paper LP duality over `R` |
| Theorem 2(1) and 2(3) (Exponential Denominators) | Exact reduced length denominator `7^floor((n - 4) / 11)` for every `n >= 4`; Nathanson lattice dilation `Delta(n) >= 7^floor((n - 4) / 11)` | Lean 4.34.0 over `Q` (`BlockCert.sound`, `lemma2_gluing_uniqueOpt`, `thm2_exp_denom_7`, `thm2_nathanson_dilation_bound`, `certB11_7_valid`) + Python verifier (`57/57` sizes `n = 4..60`) |
| Theorem 2(2) (Smooth `2^a 3^b 5^c 7^d`) | Every `2^a 3^b 5^c 7^d` (`a, b, c, d >= 0`) occurs as the exact reduced length denominator of a unique chamber optimum | Lean 4.34.0 over `Q` (`thm2_smooth_2357`, `certB8_3_valid`, `certB13_5_valid`, `certB15_7_valid`, `certB13_2_valid`) + Python verifier (`256/256` tuples) |
| Theorem 3 (Quadratic Block-Decoupling) | Universal decoupling and rational chamber LP attainment for pruned rulers and Erdos-Turan tails `E_p`; `limsup L_nonint(n) / G_Z(n) <= 2` | Lean 4.34.0 over `Q` (`exists_chamber_min`, `lemma3_universal_block_decoupling`, `thm3_pruned_ruler_decoupling`, `thm3_erdos_turan_p8q3_nonint`) + paper `R`-transfer + Singer (1938) + Baker-Harman-Pintz (2001) |
| Census and C++17 B&B Benchmark | `1,330,835` LPs across `n = 7..20` (`0` counterexamples below `G_Z(n)`), arm64 `n = 10` in `0.464 s` (`71x` vs Notik), and 3 logged null ablations | C++17 exact `__int128` Bareiss certifiers + `verify.py` witness and CSV parity |

### Explicit Trust Boundary

1. **Lean 4.34.0 Kernel (`RealGolombChamberGeometry.lean`, Rational Domain `Q`):**
   This file imports zero external libraries (pure `Init` only, no Mathlib `Real`).
   It compiles with `0` errors, `0` warnings, `0` `sorry`, `0` `admit`, `0` `native_decide`, and `0` custom axioms.
   All `150` theorems depend only on standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
   All marks, chambers (`InChamber`), uniqueness (`UniqueChamberOpt`), and LP attainment (`exists_chamber_min`) quantify over exact rationals `Q`.
   All `11` rational certificates (`5` base rulers and `6` amplifier blocks) are checked by kernel `decide`.
2. **Zero-Float Python Verifier (`verify.py`):**
   Uses only the Python standard library (`fractions.Fraction` and exact integers).
   It checks Definition 1, all `6` amplifier certificates, Lean-to-JSON parity, `57/57` consecutive sizes `n = 4..60`, and `256/256` smooth tuples.
   It also checks `10/10` pruned Singer receipts, Erdos-Turan decoupling, all `9` notable witnesses, CSV parity, `4` negative controls, and `MANIFEST.sha256`.
3. **Real-Domain Transfer and Classical Citations (in `paper/real_golomb_chamber_geometry.pdf`):**
   Transfer from rational competitors (`Q`) to real competitors (`R`) is proved in the manuscript, not in the `Init`-only Lean kernel.
   In elementary gap coordinates, every chamber is defined by an integer matrix `A` in `{-1, 0, 1}`.
   Real LP duality and vertex rationality therefore equate `Q` and `R` chamber optima.
   The asymptotic limit `limsup L_nonint(n) / G_Z(n) <= 2` combines Lean-proved `thm3_pruned_ruler_decoupling` with Singer (1938) and Baker-Harman-Pintz (2001).
   Over `Q`, Lean independently proves rational LP attainment (`exists_chamber_min`) and the quadratic Erdos-Turan family `thm3_erdos_turan_p8q3_nonint` (`L <= 4 p^2 + 55`) for odd primes `p >= 53`.
4. **C++17 Exact Branch-and-Bound (`certifiers/`):**
   Primal simplex on the dual LP with online exact `__int128` Bareiss leaf certification reproduces `G_R(n) = G_Z(n)` for `n = 6..10`.
   Every solver mode passes the mandatory `T = G_Z(n) + 1` soundness test (`ce = 1`) on `n = 6, 7, 8`.

## 3. Scope Boundaries and What Remains Open

Each claim states its exact scope explicitly:

- **Rational vs Real Domain Boundary:** Every Lean 4 theorem (`UniqueChamberOpt`, `exists_chamber_min`, Theorems 1 to 3) quantifies over exact rational marks `Q`.
  Extension to real competitors in `R^n` follows in the manuscript from real LP duality and vertex rationality of integer-matrix polyhedra.
- **Global Equality:** We do not claim a counterexample to `G_R(n) = G_Z(n)`.
  All `1,330,835` census LPs satisfy `L >= G_Z(n)`.
- **Sharp `n = 7` Fractional-Length Threshold and `n >= 8` Odd-Denominator Family:** For `n <= 6`, every feasible chamber vertex is integral (Notik `arXiv:2611.22656v3`).
  At `n = 7`, `8` of `84` non-integral vertices (`4` mirror classes: `105/2, 111/2, 119/2, 123/2` in Notik Zenodo v5 `doi:10.5281/zenodo.24918955`) have strictly fractional half-integral length; `verify.py` checks `105/2` directly.
  Our earlier `n >= 8` iff statement was incorrect, and our `30 s` `c0` descent sweep missed those `8` vertices.
  Unconditionally in Lean (`cor1_2_all_n_ge_8`), our `P_8^(3)` family (`L = 154/3`) yields exact denominator `3` for every `n >= 8`.
- **Prior-Art Credit (Theorem 1 and Corollary 1.1):** Eriksson (`doi:10.5281/zenodo.24731584`, Theorem 1.4(a)) already proved `2 L + 1` chamber-doubling lifting.
  Lu (`doi:10.5281/zenodo.24854542`, Theorem 5.4) already proved in Lean 4 that unique non-integral chamber optima exist for all `n >= 7`.
  Our Lean 4 formalizations (`thm1_doubling_uniqueOpt`, `cor1_1_all_n_ge_7`) are independent `Init`-only checks; our new results here are the `P_8^(3)` (`q = 3`, `n >= 8`) family, Theorem 2, and Theorem 3.
- **Theorem 2(2) Denominator Target:** Realizes every `2^a 3^b 5^c 7^d` as the reduced denominator of the total length `L(P)`.
  The block `B13_2` has `|det| = 4`, so individual interior marks can have a larger power of `2` than `L(P)`.
- **Theorem 3 Optimal-Face Scope:** `lemma3_universal_block_decoupling` guarantees that every optimal vertex has the exact non-integral prefix `A`.
  It does not claim global chamber uniqueness or fractional total length when the tail cancels `L(A) mod 1`.
- **C++17 Wall #1 Null Results:** Hall propagation (`hall = 0`), hard-rod closure (`rod = 0`), and complement packing cuts (`ccuts = 0`) yielded zero pruning.
  Top-8 strong branching cut `n = 10` nodes by `1.74x` but ran `3.0x` slower.

## 4. Quick Reproduction

Run the Lean kernel proof and the standalone Python verifier from this directory:

```bash
lean RealGolombChamberGeometry.lean
python3 -I -O verify.py
```

Both commands require zero extra arguments and exit with code `0`.

## 5. Bundle Contents

- [RealGolombChamberGeometry.lean](RealGolombChamberGeometry.lean): Self-contained `Init`-only Lean 4.34.0 proof (`4,894` lines, `150` theorems).
- [verify.py](verify.py): Standalone zero-float Python verification suite (`8` suites, including Lean parity, negative controls, and manifest check).
- [AUDIT.md](AUDIT.md): Section-by-section Lean proof map, prior-art split, precision controls, and negative control log.
- [MANIFEST.sha256](MANIFEST.sha256): Cryptographic SHA-256 digests for every file in this bundle.
- [certificates/amplifier_blocks_exact.json](certificates/amplifier_blocks_exact.json): Exact rational certificates for all `6` amplifier blocks.
- [certificates/cycle4_theorems_receipts.json](certificates/cycle4_theorems_receipts.json): Exact LP decoupling receipts for `10` pruned Singer instances.
- [certificates/census_n7_to_n20_summary.json](certificates/census_n7_to_n20_summary.json): Consolidated `1.33M`-LP census summary, `9` notable witnesses, and arm64 B&B logs.
- [exports/amplifier_blocks_6.csv](exports/amplifier_blocks_6.csv): Drop-in CSV table of all `6` certified amplifier blocks.
- [exports/census_n7_to_n20.csv](exports/census_n7_to_n20.csv): Drop-in CSV table of census bounds across `n = 7..20`.
- [exports/notable_witnesses.csv](exports/notable_witnesses.csv): Drop-in CSV table of `9` explicit exact-rational witnesses.
- [paper/real_golomb_chamber_geometry.pdf](paper/real_golomb_chamber_geometry.pdf): Compiled research manuscript (`real_golomb_chamber_geometry.tex` included, erratum v1.1).
- [certifiers/](certifiers/): Self-contained C++17 exact `__int128` Bareiss branch-and-bound benchmark, ablation suite, and `Makefile`.
