# Technical Audit and Proof Map (PRF-009)

**Attribution:** Drillable (AI-Assisted Research Report)
**Kernel:** Lean 4.34.0 (`Init`-only, zero Mathlib)
**Verifier:** Python 3.12 (`fractions.Fraction` and exact integers only)

## 1. Formal Proof Map (`PrimorialBarelyLonely.lean`)

The Lean file contains eight sections with `0` `sorry`, `0` `admit`, `0` `native_decide`, `0` custom axioms, and `0` warnings:

| Section | Lines | Key Declarations | Mathematical Content |
| :--- | :--- | :--- | :--- |
| Section 1 | 31-199 | `iabs`, `distLe`, `distLt`, `distGe`, `distGt`, `iabs_sub_mul_ge_of_rem`, `iabs_sub_mul_ge_centered` | Exact integer torus-distance predicates and remainder lower bounds |
| Section 2 | 200-343 | `bezout`, `bezout_spec`, `mod_inv_exists`, `exists_unit_neg_sgn`, `nat_gcd_div_gcd` | Extended Euclidean algorithm and coprime modular inverses |
| Section 3 | 344-527 | `pigeonhole_nat`, `dirichlet_approx_rat` | Finite pigeonhole principle and rational Dirichlet approximation theorem |
| Section 4 | 528-1070 | `inV1`, `isFirstUnit`, `thm1_even_vacuous`, `thm1_spectral_gap_coprime`, `thm1_upper`, `thm1_lower_tight`, `thm1_lower_blr` | Theorem 1: exact tight and barely lonely regimes, odd-`n` non-vacuity, spectral gap `c - k` |
| Section 5 | 1071-1727 | `inV2`, `isFirstTwoUnits`, `thm2_lower`, `thm2_upper`, `thm2_e8_sporadic_1`, `thm2_e8_sporadic_2`, `thm2_sharp_a_max_failure_e8`, `thm2_even_n_universal` | Theorem 2: dual-modification law, universal even-`n` family, `E_8 #1/#2`, and `a = 3` sharpness failure |
| Section 6 | 1728-2721 | `inV3`, `uncovered_rational_in_interval`, `thm3_upper_half_divides`, `thm3_lower_half_r1`, `exists_mid_unit`, `thm3_lower_half_ge14` | Theorem 3: unconditional resolution of Zhang Question 5.1 for all `n >= 14` |
| Section 7 | 2722-3261 | `satisfiesGW`, `inV4`, `gw_interval_retained_and_self`, `thm4_largest_runner_gw` | Theorem 4: multi-runner Goddyn-Wong necessity for the largest accelerated runner |
| Section 8 | 3262-3940 | `thm5_cancellation_identity`, `thm5_top_end_r2_gw`, `thm5_b1_constraints`, `thm5_no_coprime_in_dyadic`, `thm5_case1_p0_margins`, `thm6_n6_gw_empty`, `thm6_rs_margins`, `thm6_primorial_tight_cor`, `thm1_n5_u3_witness`, `thm6_n7_w12_lt_one`, `thm6_peak_n211_lt_one` | Theorem 5 Diophantine locking and Case I margins; Theorem 6 algebraic margins and peak witnesses |

### Axiom Check

Every major theorem in Sections 1 to 8 uses only the standard Lean axioms:

- `propext`
- `Classical.choice`
- `Quot.sound`

`thm6_n7_w12_lt_one` uses zero axioms.
No custom axioms, `sorry`, `admit`, `native_decide`, or `ofReduceBool` tokens appear anywhere in the file.

## 2. Prior-Art Split

We separate published baselines from new contributions:

1. **Zhang (`arXiv:2608.13599`):**
   - Prior work: proved the Goddyn-Wong sufficiency criterion for single-speed accelerations and gave the `N = 32` (`n = 31, w = 90`) counterexample to `max V < 2 N`.
     Zhang also posed Open Questions 5.1 to 5.4, with Question 5.1 checked for `N <= 45, w <= 10 N`.
   - New here: Theorems 4 and 5 prove necessity for the largest runner (general `k`) and both runners (`k = 2` top-end window) toward Question 5.2.
     Theorem 6 proves the sharp `(1/2) n ln n` envelope on accelerated tight sets and an unconditional `(1/2) n ln n` lower bound on any universal `B(n)` for Question 5.4.
     C++20 scans extend Question 5.2 to `N <= 250` (`2`-speed) and `N <= 65` (`3`-speed), and Question 5.3 through `5`-speed modifications.
2. **Haoqin Zhang (`10.5281/zenodo.25458894`, 20 Dec 2026):**
   - Prior work: *Primorial thresholds in the lonely runner spectrum under one-speed replacements* predates our 26 Dec 2026 release.
     It establishes the primorial threshold `1 + prod_{p <= 2k} p` for one-speed replacements, the exact upper-half formula, and the lower-half exception classification.
   - Calibration here: Theorems 1 and 3 overlap directly with Haoqin Zhang's preprint, so we make no priority claim on them.
     This package contributes the independent `Init`-only Lean 4.34.0 formalization of Theorems 1 and 3 alongside novel Theorems 2, 4, 5, and 6.
3. **Yi, Gill, Kim, and Bu (`arXiv:2610.40694v3`):**
   - Prior work: defined barely lonely runner sets, classified `E_n` for `n <= 7`, and searched `n = 8` up to `H <= 256` (`17` sporadic sets).
     They also stated Conjecture 1.20 that every barely lonely set has a distinct Schur triple `a + b = c`.
   - New here: Theorem 2 identifies `E_8 #1` (`[1,2,3,4,5,7,18,40]`) and `E_8 #2` (`[1,2,3,4,5,7,18,80]`) as members of the `(3, 2, 5, a)` family.
     The exact census extends `n = 8` by `+65` to `H = 321` (zero new sporadic sets) and maps `n = 9..21`, certifying `45` new non-trivial sets with `0` Schur-free counterexamples.

## 3. Six Scope and Precision Controls

1. **Theorem 1 parity and witness:** Even `n >= 6` has `c_1(n - 1) = 2`, so the hypothesis `2 <= k < c_1(n - 1)` is vacuous (`thm1_even_vacuous`).
   Regime 2 uses the exact modular inverse `u*` with `c u* = 1 (mod m)`.
   At `n = 5, k = 2`, `u* = 3` attains `2/11` while `u = 1` fails (`thm1_n5_u3_witness`).
2. **Theorem 2 wrap-around and boundaries:** The lower bound explicitly enforces `s n + 1 >= k s d + k + s` (`thm2_lower`).
   Lean proves the `a = a_max + 1 = 3` failure at `n = 8` (`thm2_sharp_a_max_failure_e8`), and `verify.py` confirms `19` sharp boundary failures.
3. **Theorem 3 interval connectedness and runner convention:** Both `I_-(u)` and `I_+(u)` are strictly non-empty closed intervals across `n >= 14`, including `r = n / 2` at `u = 1`.
   The paper and Lean file bridge `n` moving speeds to Zhang's `N = n + 1` runners explicitly.
4. **Theorem 4 preconditions:** Requires `r_k > n / 2` (`r_k >= 4`) and `2 <= m_k < N / 2` (`thm4_largest_runner_gw`).
   Every smaller pair `(r_j, m_j)` must satisfy `m_j * ((r_k - r_j) + (m_k * (N - r_k) - 1)) < r_k`.
   Whenever `r_k` divides `m_j * r_j`, the pair must also satisfy `m_k * r_k <= m_j * r_j`.
5. **Theorem 5 top-end window and Case I floor:** Scoped strictly to `k = 2` under `(m_1 + m_2) s_1 <= r_1` and `m_1 (Delta + m_2 s_2 - 1) < r_2`.
   Case I sets `A = max(floor((m_2 + 1) / (2 P*)) + 1, p_0)` so primes below `p_0` never enter `[A, B]` (`thm5_case1_p0_margins`).
   All `7,448` unique squarefree even supports (`s_2 <= 50, m_2 <= 50`) are certified by exact `p_0`-tiling (`y_{i+1} <= 2 y_i - 1`).
6. **Theorem 6 Rosser-Schoenfeld citations and scope:** Uses Rosser and Schoenfeld (1962) Theorem 9 (3.32) (`theta(x) < 1.01624 x`) and Theorem 10 (`theta(x) > 0.84 x` for `x >= 101`).
   Scoped strictly to accelerated tight baselines (`T_1(n)` and `T_gw(n)`), plus the unconditional `(1/2) n ln n` lower bound on any universal `B(n)`.

## 4. Negative Controls Verified

`verify.py` executes four explicit negative controls on every run:

1. **Wrong Theorem 1 residue:** `u = 1` (`t = 10 / 44`) on `V_{5,2}` gives distance `< 2 / 11` (also proven in Lean as `thm1_n5_u3_witness`).
2. **Corrupted speed set:** Replacing `18` by `19` in `E_8 #1` fails exact `5 / 41` sweep-line certification with an explicit rational counterexample.
3. **Theorem 2 sharp boundary failure:** `a = a_max + 1 = 3` (`s = 15`) at `n = 8, d = 2, k = 3` fails `15 / 121` certification with an explicit witness.
4. **Manifest tamper check:** Flipping a single hex character in a SHA-256 digest is detected and rejected.
