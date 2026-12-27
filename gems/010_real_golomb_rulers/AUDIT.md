# Technical Audit and Proof Map (PRF-010)

**Attribution:** Drillable (AI-Assisted Research Report)
**Kernel:** Lean 4.34.0 (`Init`-only, zero Mathlib)
**Verifier:** Python 3.12 (`fractions.Fraction` and exact integers only)

## 1. Formal Proof Map (`RealGolombChamberGeometry.lean`)

The Lean file contains seven sections with `0` `sorry`, `0` `admit`, `0` `native_decide`, `0` custom axioms, and `0` warnings:

| Section | Lines | Key Declarations | Mathematical Content |
| :--- | :--- | :--- | :--- |
| Section 1 | 22-319 | `Q`, `qEq`, `qLe`, `qLt`, `qAdd`, `qSub`, `qMul`, `qIsInt`, `exists_common_den` | Exact rational arithmetic and finite common-denominator reduction |
| Section 2 | 320-429 | `IsRuler`, `InChamber`, `UniqueChamberOpt`, `isRuler_to_int`, `inChamber_to_int` | Real 1-separated Golomb rulers, polyhedral chambers, and unique chamber optimality |
| Section 3 | 430-673 | `doubleRuler`, `iterDouble`, `thm1_doubling_isRuler`, `thm1_doubling_uniqueOpt`, `thm1_iter_uniqueOpt`, `iterDouble_len_step` | Theorem 1: universal chamber-doubling lifting and exact length recurrence |
| Section 4 | 674-1598 | `FixedCert`, `FixedCert.sound`, `AmplifierSpec`, `BlockCert`, `BlockCert.sound`, `lincomb_eq_single` | Kernel-verified exact dual linear-combination engine for fixed and parametric blocks |
| Section 5 | 1599-2144 | `glueRuler`, `lemma2_gluing_isRuler`, `lemma2_gluing_uniqueOpt` | Lemma 2: cross-bridge separation and block-triangular dual uniqueness |
| Section 6 | 2144-3830 | `glueRuler_band_order`, `lemma3_universal_block_decoupling`, `exists_chamber_min`, `lemma3_prune_short_diffs`, `thm3_pruned_ruler_decoupling`, `erdosTuran_isIntGolomb`, `thm3_erdos_turan_decoupling` | Lemma 3, chamber LP vertex attainment, pruned rulers, and Erdos-Turan quadratic family |
| Section 7 | 3831-4894 | `certOGR4_valid`, `certB11_7_valid`, `ogr4_uniqueOpt`, `p7_uniqueOpt`, `p8_q3_uniqueOpt`, `cor1_1_all_n_ge_7`, `cor1_2_all_n_ge_8`, `thm2_exp_denom_7`, `thm2_nathanson_dilation_bound`, `thm2_smooth_2357`, `thm3_erdos_turan_p8q3_nonint` | All 11 kernel-decided certificates, Corollaries 1.1-1.2, Theorem 2(1)-(3), and unconditional Theorem 3 family |

### Axiom Check

Every single one of the `150` theorems in Sections 1 to 7 uses only standard Lean axioms:

- `propext`
- `Classical.choice`
- `Quot.sound`

All `11` certificate validity theorems (`certOGR4_valid` through `certB15_7_valid`) reduce purely in the kernel via `decide`.
No custom axioms, `sorry`, `admit`, `native_decide`, or `ofReduceBool` tokens appear anywhere in the file.

## 2. Prior-Art Split

We separate published baselines from new contributions:

1. **Notik (`arXiv:2611.22656v3`, Zenodo v5 `doi:10.5281/zenodo.24918955`):**
   - Prior work: proved `G_R(n) = G_Z(n)` for `n <= 10`, enumerated all feasible chamber vertices for `n <= 7`, and exhibited `P_7` (`L = 42`, `q = 2`) and a `12`-mark witness (`L = 121`).
     Every feasible vertex for `n <= 6` is integral.
     At `n = 7`, `76` of `84` non-integral vertices have integer length and `8` (`4` mirror classes: `105/2, 111/2, 119/2, 123/2` in `data/n7_nonintegral_chambers.json`) have strictly fractional half-integral length.
     Notik also posed Section 10 Question 4 asking how close non-integral chamber optima can come to `G_Z(n)`.
   - Erratum v1.1 (2026-12-27): our first release misread Notik Table 3 as having only integer lengths at `n = 7` and claimed `L not in Z` iff `n >= 8`.
     Notik's peer-review report corrected this to `n >= 7`.
     `verify.py` now independently certifies her `n = 7` witness `(0, 29/2, 47/2, 28, 63/2, 34, 105/2)` (`|det| = 2`).
     The `30 s` `c0` descent sweep did not hit those `8` vertices, so the archived sweep CSV keeps `None` with an explicit note in the manuscript.
   - New here: `P_8^(3)` (`L = 154/3`) yields exact denominator `3` for all `n >= 8` under doubling (`cor1_2_all_n_ge_8`, Lean file unchanged).
     Theorem 2 proves exponential denominator growth `7^floor((n - 4) / 11)` and simultaneous `2^a 3^b 5^c 7^d` realizability.
     Theorem 3 establishes quadratic-length non-integral chamber optima with `limsup L_nonint(n) / G_Z(n) <= 2`.
     The census finds a unique `n = 9` witness at `L = 52` (ratio `1.182`) and a unique `n = 12` witness at `L = 353/3 < 121`.
2. **Eriksson (29 Nov 2026, `doi:10.5281/zenodo.24731584`):**
   - Prior work: Theorem 1.4(a) already proved the `2 L + 1` chamber-doubling lifting (our Theorem 1).
     Section 7 asked when optimal length can be fractional (Q2) and whether arbitrarily large denominators occur (Q3).
   - New here: our `P_8^(3)` family (`q = 3` for all `n >= 8`) and Theorem 2 (`q_max(n) >= 7^floor((n - 4) / 11)` and `2^a 3^b 5^c 7^d` realizability) answer parts of Q2 and Q3.
3. **Lu (5 Dec 2026, `doi:10.5281/zenodo.24854542`):**
   - Prior work: Theorem 5.4 already proved in Lean 4 that unique non-integral chamber optima exist for every `n >= 7`.
   - Status here: `cor1_1_all_n_ge_7` is an independent `Init`-only Lean 4 formalization of the same existence statement.
4. **Nathanson (`arXiv:2608.07416`, 2026):**
   - Prior work: defined `Delta`-separated Sidon sets, linked by Notik to real Golomb rulers on `(1 / Delta) Z`.
   - New here: `thm2_nathanson_dilation_bound` proves that capturing all `n`-mark chamber optima requires exponential dilation `Delta(n) >= 7^floor((n - 4) / 11)`.
5. **Computational Equality Baselines (Genkin, Park-Ara, Tusar, Kyzlasov, Ma-Zhang, Levinstein, 2026):**
   - Prior work: proved `G_R(n) = G_Z(n)` up to `n = 14` and local optimality of largest-gap Singer cuts.
   - New here: our C++17 dual-simplex solver with exact `__int128` Bareiss leaves runs `71x` faster than Notik Table 1 on arm64 (`n = 10` in `0.464 s`).
     We also log honest negative results for three candidate pruning and cut families.

## 3. Six Scope and Precision Controls

1. **Rational vs real domain boundary:** All `150` Lean 4 theorems (`UniqueChamberOpt`, `exists_chamber_min`, Theorems 1 to 3) quantify over exact rationals `Q` (`Init`-only).
   Transfer to real competitors in `R^n` is proved in the manuscript by real LP duality and vertex rationality for integer-matrix chambers.
2. **Single-gap minimum difference:** Every amplifier block has `d_(1)` equal to a single elementary gap `g_{t_0}` (`BlockCert.sound` enforces `order[0] = (t0, t0 + 1)`).
3. **Length denominator vs mark LCM:** Theorem 2(2) (`thm2_smooth_2357`) applies strictly to the reduced denominator of total length `L(P)`.
   Block `B13_2` has `|det| = 4` while its slope `1 + 2 y_0 = 191 / 2` has denominator `2`.
4. **Stage ordering coprimality:** `B8_3` has slope numerator `95 = 5 * 19`, so `thm2_smooth_2357` runs `B8_3` before `B13_5` (`323`), `B15_7` (`629`), and `B13_2` (`191`), all coprime to `210`.
5. **Theorem 3 optimal-face scope:** `lemma3_universal_block_decoupling` certifies that every optimal vertex carries the exact non-integral prefix `A`.
   It does not claim global uniqueness or fractional total length when the tail cancels `L(A) mod 1`.
6. **Benchmark reproducibility:** Primary B&B timings come from archived single-core Apple arm64 runs (`n = 10` in `0.464 s`, `41,141 LP/s`, `71x` vs Notik).
   Every solver mode passes the mandatory `T = G_Z(n) + 1` soundness check (`ce = 1`) on `n = 6, 7, 8`.

## 4. Negative Controls Verified

`verify.py` executes four explicit negative controls on every run:

1. **Corrupted mark separation:** Perturbing mark `1` of `P_8^(3)` from `7/3` to `8/3` is rejected by exact Definition 1 checking.
2. **Corrupted dual multiplier:** Changing `y_0` of `P_8^(3)` from `11/3` to `12/3` is rejected by exact linear-system certification.
3. **Invalid amplifier threshold:** Lowering `s_min` of `B11_7` from `11/2` to `5` is rejected by adjacent-row feasibility checking.
4. **Manifest tamper check:** Flipping a single hex character in a SHA-256 digest is detected and rejected.
