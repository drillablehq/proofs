# Primorial Spectral Gaps and Barely Lonely Runners (PRF-009)

**Attribution:** Drillable (AI-Assisted Research Report)
**Status:** Verified in Lean 4.34.0 (`Init`-only) and zero-float Python 3.12

## 1. Plain-Language Summary

Consider `n` moving runners and one stationary runner on a unit circle.
Each moving runner has a positive integer speed in a primitive set `V`.
The maximum loneliness `ML(V)` is the largest distance the stationary runner keeps from all moving runners.
A speed set `V` is tight when `ML(V) = 1 / (n + 1)` and barely lonely when `ML(V) < 1 / n`.

This package proves six exact theorems about barely lonely and tight runner sets.
It independently formalizes Open Question 5.1 of Zhang (`arXiv:2608.13599`) for all runner counts `N >= 7`.
Prior Zenodo preprint `10.5281/zenodo.25458894` (Haoqin Zhang, 20 Dec 2026) predates our release on Theorems 1 and 3.
Our package adds pure-kernel Lean 4 proofs for all six theorems, plus novel Theorems 2, 4, 5, and 6.
It resolves Open Question 5.2 of Zhang for all two-speed accelerated baselines in the top-end window.
It establishes the sharp `(1/2) n ln n` height envelope for accelerated tight sets toward Zhang Question 5.4.
It identifies the first two sporadic octuples of Yi, Gill, Kim, and Bu (`arXiv:2610.40694v3`).
It also certifies `45` new non-trivial barely lonely sets across `n = 9..21` (`10` to `22` runners).

### Prior-Art Calibration (Zenodo Audit v1.1)

A December 2026 Zenodo audit identified prior concurrent work on single-speed replacements:

- **Haoqin Zhang (`10.5281/zenodo.25458894`, 20 Dec 2026):** *Primorial thresholds in the lonely runner spectrum under one-speed replacements*.
  This preprint predates our 26 Dec 2026 release on the primorial threshold family (Theorem 1) and Question 5.1 (Theorem 3).
  We make no priority claim over Haoqin Zhang on Theorems 1 or 3.
  Our contribution on Theorems 1 and 3 is the standalone `Init`-only Lean 4.34.0 formalization.
- **Uncontested in this package:** Theorem 2 (dual-modification family and `E_8 #1/#2`) and Theorems 4 and 5 (multi-runner and `k = 2` Q5.2 necessity). Theorem 6 (`(1/2) n ln n` envelope) and the `n = 8..21` exact census (`45` new sets) also remain uncontested.

## 2. Headline Results and Verification Boundary

| Theorem or Artifact | Main Statement | Verification Layer |
| :--- | :--- | :--- |
| Theorem 1 (Primorial Spectral Gap) | Exact `ML(V_{n,k})` and spectral gap `c - k` for odd `n >= 5`, `2 <= k < c_1(n - 1)` | Lean 4.34.0 (`thm1_upper`, `thm1_lower_tight`, `thm1_lower_blr`) |
| Theorem 2 (Master Dual Family) | Exact `ML = s / (s n + 1)` on the jointly guarded domain, universal even-`n` family, `E_8 #1/#2`, and `a = 3` sharpness failure at `n = 8` | Lean 4.34.0 (`thm2_lower`, `thm2_upper`, `thm2_even_n_universal`, `thm2_e8_sporadic_1`, `thm2_e8_sporadic_2`, `thm2_sharp_a_max_failure_e8`) + Python verifier (`19` boundary failures) |
| Theorem 3 (Zhang Question 5.1) | Upper half requires `r | w`; lower half has zero barely lonely sets for all `n >= 14`; exact `12` sets for `n <= 13` | Lean 4.34.0 (`thm3_upper_half_divides`, `thm3_lower_half_r1`, `thm3_lower_half_ge14`) + Python verifier (`n = 4..13`) |
| Theorem 4 (Multi-Runner Necessity) | Largest accelerated runner `(r_k, m_k)` satisfies Goddyn-Wong under explicit separation and minimality bounds on all smaller pairs | Lean 4.34.0 (`thm4_largest_runner_gw`) |
| Theorem 5 (Zhang Question 5.2, `k = 2`) | Both runners satisfy Goddyn-Wong in the top-end window `(m_1 + m_2) s_1 <= r_1` and `m_1 (Delta + m_2 s_2 - 1) < r_2` | Lean 4.34.0 (`thm5_top_end_r2_gw`, `thm5_b1_constraints`, `thm5_no_coprime_in_dyadic`, `thm5_case1_p0_margins`) + Python (`7,448` base supports) + Nagura (1952) |
| Theorem 6 (`(1/2) n ln n` Envelope) | `max V < n ln n` on accelerated tight sets (`n >= 6`), peak at `(211, 210, 1050)`, `limsup = 1/2` | Lean 4.34.0 (`thm6_n6_gw_empty`, `thm6_rs_margins`, `thm6_primorial_tight_cor`, `thm6_peak_n211_lt_one`) + Python (`481` pairs) + Rosser-Schoenfeld (1962) |
| Exact Census (`n = 8..21`) | `331,964,164,632` search nodes, `45` new non-trivial `E_9..E_21`, `+65` extension at `n = 8`, `0` Schur-free sets | C++20 certifiers + independent zero-float Python verifier |

### Explicit Trust Boundary

1. **Lean 4.34.0 Kernel (`PrimorialBarelyLonely.lean`):**
   This file imports zero external libraries (pure `Init` only).
   It compiles with `0` errors, `0` warnings, `0` `sorry`, `0` `admit`, `0` `native_decide`, and `0` custom axioms.
   Every major theorem depends only on standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
   All distance predicates use exact cross-multiplied integer inequalities over rational times `tNum / tDen`.
2. **Zero-Float Python Verifier (`verify.py`):**
   Uses only the Python standard library (`fractions.Fraction` and exact integers).
   It independently certifies the finite base cases of Theorems 3, 5, and 6.
   It also verifies every set in `certificates/verified_blr_dataset.json`, CSV export parity, negative controls, and `MANIFEST.sha256`.
3. **Classical Number-Theoretic Theorems (in `paper/barely_lonely_runners.pdf`):**
   Theorem 5 invokes Bertrand's postulate and Nagura (1952) for prime existence when `max(s_2, m_2) > 50`.
   Theorem 6 invokes Rosser and Schoenfeld (1962) Theorem 9 (3.32), Theorem 10, and the Prime Number Theorem.
   The algebraic inequalities feeding those bounds are proven in Lean (`thm5_case1_p0_margins`, `thm6_rs_margins`).
4. **C++20 Exhaustive Search (`certifiers/`):**
   Exact integer hitting-set and sweep-line solvers certify absence of additional sets inside the searched ceilings.
   Every discovered set is independently re-verified by `verify.py`.

## 3. Scope Boundaries and What Remains Open

Each theorem states its exact domain explicitly:

- **Theorem 1:** Non-vacuous only for odd `n >= 5` (`thm1_even_vacuous` proves even `n >= 6` is vacuous).
  Regime 2 requires the exact modular inverse `u*` with `c u* = 1 (mod n - 1)`.
- **Theorem 2:** Lean certifies exactness on the overlapping domain of `thm2_lower` and `thm2_upper`, including the wrap-around guard `s n + 1 >= k s d + k + s`.
  Lean also certifies the universal even-`n` family, `E_8 #1/#2`, and the `a = a_max + 1 = 3` failure at `n = 8` (`thm2_sharp_a_max_failure_e8`).
  Broader `a_max + 1` and `c_2(m)` boundary failures (`19` cases) are verified by the zero-float Python verifier.
- **Theorem 3:** Lean certifies upper-half divisibility necessity, `r = 1` for `n >= 6`, and lower-half exclusion for all `n >= 14`.
  Combined with the exact Python finite sweep on `n = 4..13` (`w <= 87`), this resolves Zhang Question 5.1 for all `N >= 7`.
- **Theorem 4:** Requires `n >= 6`, `N = n + 1`, largest runner `r_k > n / 2` (so `r_k >= 4`), and `2 <= m_k < N / 2`.
  Every smaller accelerated pair `(r_j, m_j)` must satisfy `m_j * ((r_k - r_j) + (m_k * (N - r_k) - 1)) < r_k`.
  Every smaller pair must also satisfy `m_k * r_k <= m_j * r_j` whenever `r_k` divides `m_j * r_j`.
- **Theorem 5:** Scoped strictly to `k = 2` in the top-end window `(m_1 + m_2) s_1 <= r_1` and `m_1 (Delta + m_2 s_2 - 1) < r_2`.
  General `k >= 3` and small `r_1` outside this window remain open.
- **Theorem 6:** Scoped strictly to accelerated tight baselines (`T_1(n)` and `T_gw(n)`).
  It gives an unconditional `(1/2) n ln n` lower bound on any universal `B(n)` in Zhang Question 5.4.
  Whether non-accelerated tight sets obey `O(n ln n)` remains open.

## 4. Quick Reproduction

Run the Lean kernel proof and the standalone Python verifier from this directory:

```bash
lean PrimorialBarelyLonely.lean
python3 verify.py
```

Both commands require zero flags and exit with code `0`.

## 5. Bundle Contents

- [PrimorialBarelyLonely.lean](PrimorialBarelyLonely.lean): Self-contained `Init`-only Lean 4.34.0 proof file (`3,940` lines).
- [verify.py](verify.py): Standalone zero-float Python verification suite (`10` suites, including negative controls and manifest check).
- [AUDIT.md](AUDIT.md): Section-by-section proof audit, prior-art split, and negative control log.
- [MANIFEST.sha256](MANIFEST.sha256): Cryptographic SHA-256 hashes for every file in this bundle.
- [certificates/verified_blr_dataset.json](certificates/verified_blr_dataset.json): Consolidated exact dataset (`45` new `E_9..E_21`, `99` trivial, `24` new `n = 8`, `17` published `E_8`, `20` non-multiple hits).
- [certificates/known_n8_sporadic_2610_40694.json](certificates/known_n8_sporadic_2610_40694.json): Reference baseline of the `17` published `E_8` sporadic sets.
- [exports/new_e9_to_e21_45.csv](exports/new_e9_to_e21_45.csv): Drop-in CSV table of all `45` new non-trivial barely lonely sets.
- [exports/census_coverage_n8_to_n21.csv](exports/census_coverage_n8_to_n21.csv): Drop-in CSV table of exact census ceilings and node counts across `n = 8..21`.
- [paper/barely_lonely_runners.pdf](paper/barely_lonely_runners.pdf): Compiled 18-page research manuscript (`barely_lonely_runners.tex` and 3 vector figures included).
- [certifiers/](certifiers/): Exact zero-float C++20 reference solvers (`c1`, `c5`, `c7`, `c9`, and `Makefile`).
