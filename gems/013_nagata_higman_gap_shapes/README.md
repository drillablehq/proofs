# All-Durfee-Size Positive Resolution of Goel Conjecture 11.6 and Samoilov (1, 3)

**Attribution:** Drillable (AI-Assisted Research Report)
**Target Reference:** Dave Goel, *Improving Razmyslov's (1974) bound* (`arXiv:2611.26641`; expanded `Zenodo:24488431`, v1.96, Nov 2026).
**Other Citations:** L. M. Samoilov (2010); U. Vishne (2002, 2011).

## 1. Summary

This package resolves two open problems in polynomial identity theory and the symmetric-group formulation of the Nagata-Higman problem.
First, it certifies the exact polynomial identity degree of `M_{1,3}(Lambda)` in characteristic zero.
Second, it proves the positive half of Goel Conjecture 11.6 for every Durfee size `d >= 1` and settles all 27 self-conjugate partitions of size `N <= 15`.

Each result states its exact verification layer below.
No blanket claim says every step lives inside Lean 4.

| Result | Scope | Certified Outcome | Verification Layer |
| :--- | :--- | :--- | :--- |
| **Theorem 1** (Samoilov at `(1, 3)`) | Characteristic `0`, `M_{1,3}(Lambda)` | `PIdeg(M_{1,3}(Lambda)) = 13` | Lower bound: two-prime C++ Fourier engine (`c1a_fourier_samoilov_and_conj11_6.cpp`, `p = 65521, 65519`) + Goel Prop. 11.12; upper bound: Samoilov (2010) / Corollary 3b; Lean `samoilov_1_3_is_13` checks only the arithmetic value `(1+1)*(2*3+1)-1 = 13` |
| **Theorem 2** (All 27 shapes `N <= 15`) | All self-conjugate `lambda` with `N <= 15` | 27/27 shapes match Conjecture 11.6; final `(6,3,3,1,1,1)` has `U = 0` | Two-prime C++ (`N = 12, 13`), analytic Theorem 3 (`N = 14`), and mod-251 `S_14` C++ engine (`c2_s14_633111_mod251.cpp`, `s14_633111_results_135.tar.gz`) |
| **Theorem 3** (Positive half, all `d >= 1`) | Every self-conjugate gap shape `lambda` | Explicit symplectic Jack `alpha = 1/2` witness `g_lambda != 0` with `Phi(g_lambda) in U_lambda` | Full 5-lemma paper proof in [`THEOREM_SUMMARY.md`](THEOREM_SUMMARY.md), Lean `4.34.0` core algebraic lemmas, and 5-suite Python verifier |
| **Corollary 3a** (Gap corner PI degrees) | All gap shapes and all `d = 2` gaps | `PIdeg(oplus M_{k, a_{k+1}+k}(Lambda)) = |lambda| - 1`; closed-form `g_{a,b}` eliminates 1024-case check | Paper proof from Theorem 3, Lean `4.34.0` (`summation_by_parts_gab`, `gab_vanishes_of_double_comm_zero`, `ma_perturbation_cancellation`), Python checks |
| **Corollary 3b** (Samoilov upper bound) | All `0 <= k <= l` | Re-proves `PIdeg(M_{k,l}(Lambda)) <= (k+1)(2l+1) - 1` | Paper proof via `F_{k,l} = (z_0...z_k)^{l-k} Delta^2`, Lean `4.34.0` (`pigeonhole_fin_succ`, `samoilov_upper_bound_degree`, `samoilov_block_path_dichotomy`) |

## 2. Prior-Art Calibration and Explicit Exclusions

- **Credited Prior Art:** Dave Goel (`arXiv:2611.26641`; `Zenodo:24488431`, v1.96) stated Conjecture 11.6 and proved hooks (`d = 1`).
  Goel also proved the `A_k` family (Theorem 5.12), staircases `St_m` (Theorem 8.15), and `PIdeg(M_{2,2}(Lambda)) = 14` (Theorem 11.11).
- **Remark 11.13(3) Citation Note:** The explicit note leaving `(1, 3)` open appears in expanded `Zenodo:24488431` (Remark 11.13(3)).
  It does not appear in the concise `arXiv:2611.26641` text.
- **Classical Foundations:** Amitsur-Levitzki (1950), Rosset (1976), Berele-Regev (1987), Macdonald (*Symmetric Functions and Hall Polynomials*, Ch. VI), Vishne (2002, 2011), and Samoilov (2010).
- **Explicit Exclusions (Not Claimed):** This package claims zero improvements to `d(5) = 15` (`Zenodo:24911129`, 2026).
  It also claims zero improvements to `d(n) < 4n^2/5` or `d(6)` upper bounds (`Zenodo:25552930`, `Zenodo:25552931`, 2026).
  Scope stays strictly on Goel Conjecture 11.6 and Samoilov's conjecture at `(1, 3)`.

## 3. Exact Trust Boundary

1. **Lean 4.34.0 Kernel Proof ([`NagataHigmanGapShapes.lean`](NagataHigmanGapShapes.lean)):**
   - Imports zero external libraries (`Init`-only, zero Mathlib).
   - Contains `78` total theorems and lemmas, with `17` headline `#print axioms` checks plus `samoilov_1_3_is_13` (arithmetic value `(1+1)*(2*3+1)-1 = 13` only).
   - Compiles with `0` errors, `0` warnings, `0` `sorry`, `0` `admit`, `0` `native_decide`, and `0` custom axioms.
   - Uses only `[propext, Quot.sound]` (not even `Classical.choice`).
   - Core formalized declarations: `BiGradedRing.m11_square_decomp`, `BiGradedRing.m11_nilpotent_sq_zero`, `BiGradedRing.m11_sandwich_NXN_zero`, `BiGradedRing.m11_double_commutator_zero`, `summation_by_parts_gab`, `gab_vanishes_of_double_comm_zero`, `ma_perturbation_cancellation`, `pigeonhole_fin_succ`, `samoilov_upper_bound_degree`, `samoilov_block_path_dichotomy`, `StarTree.hSym_diff_recursion`, `StarTree.vandermonde_mul_hSym_in_ideal`, `StarTree.star_tree_lemma`, `StarTree.mul_u_hSym_pair`, `jack_degree_identity`, `gap_witness_degree`, and `samoilov_1_l_degree`.
2. **Paper Analytic Proof ([`THEOREM_SUMMARY.md`](THEOREM_SUMMARY.md)):**
   - Proves all five lemmas of Theorem 3 in characteristic zero.
   - Paper steps outside Lean 4 cover Picard block-diagonalization, Amitsur-Levitzki/Rosset, and Macdonald Jack Pieri rules.
   - They also cover Berele-Regev hook Cauchy independence, monic non-zero-divisor descent, and Mason-Stothers with Gorenstein socles.
   - **Open Scope:** The negative ("only if") direction of Conjecture 11.6 remains open for general `N >= 16`.
3. **Standalone C++ Fourier Certifiers:**
   - `c1a_fourier_samoilov_and_conj11_6.cpp` uses two primes (`65521`, `65519`, both `> 13`) in Young's seminormal form, where denominators divide `12!`.
   - `c2_s14_633111_mod251.cpp` uses `p = 251 > 15` with centered residues in `[-125, 125]` and block size `B = 512`.
   - Since `512 * 125 * 125 = 8,000,000 < 2^23`, IEEE-754 float32 `cblas_sgemm` products stay bit-exact.
   - Nonsingularity modulo `251` on all `135/135` irreps of `S_14` proves `U_{(6,3,3,1,1,1)} = 0` unconditionally over `Q`.
4. **Standalone Python Verifier ([`verify.py`](verify.py) and [`verify_all_durfee_theorem.py`](verify_all_durfee_theorem.py)):**
   - Runs under `python3 -I -O -W error` with explicit fail-closed checks (zero `assert` statements).
   - Verifies `MANIFEST.sha256`, Lean compilation and axioms, C++ source pins, `s14_633111_results_135.tar.gz`, receipt logs, and all five independent verification suites.

## 4. Verification, Replay, and Proof Review

### Automated Release Checks (Fast)

Run these commands from this directory with zero extra flags:

```bash
python3 -I -O -W error verify.py
lean NagataHigmanGapShapes.lean
shasum -a 256 -c MANIFEST.sha256
```

These commands check file digests, compile Lean, run the five Python suites, and audit archived C++ logs and tarballs.
They do not re-execute the C++ Fourier engines or machine-check the paper proof in `THEOREM_SUMMARY.md`.

### Full C++ Computational Replay

To rebuild and replay the exact C++ Fourier engines on Linux (`g++`, OpenMP, OpenBLAS):

```bash
make all
./c1a_fourier
./c2_s14 --run-s14 /tmp/s14_633111
```

Expect about `8` minutes for `c1a_fourier` on `16` threads and `2` hours for `c2_s14` on `20` threads.

### Mathematical Proof Review

Review [`THEOREM_SUMMARY.md`](THEOREM_SUMMARY.md) directly to verify the five-lemma paper proof of Theorem 3 and its external citations.
Automated checks require Python `3.10+` with `numpy` and `sympy`, plus Lean `4.34.0`.

## 5. Files

- [`README.md`](README.md): Release overview, theorem table, exclusions, trust boundary, and quick verification.
- [`AUDIT.md`](AUDIT.md): Independent audit notes, Lean axiom trace, receipt cross-checks, and scope disclosures.
- [`THEOREM_SUMMARY.md`](THEOREM_SUMMARY.md): Complete five-lemma analytic proof of Theorem 3 and verification inventory.
- [`NagataHigmanGapShapes.lean`](NagataHigmanGapShapes.lean): `Init`-only Lean `4.34.0` formalization (`78` theorems/lemmas, `17` `#print axioms` checks).
- [`verify.py`](verify.py): Zero-flag fail-closed release verifier (`MANIFEST.sha256`, Lean, archive, logs, and Python suites).
- [`verify_all_durfee_theorem.py`](verify_all_durfee_theorem.py): Independent five-suite symbolic and direct supermatrix verifier.
- [`c1a_fourier_samoilov_and_conj11_6.cpp`](c1a_fourier_samoilov_and_conj11_6.cpp): Exact two-prime `S_11` and `S_12` Fourier engine.
- [`c1a_samoilov_and_conj11_6_receipt.log`](c1a_samoilov_and_conj11_6_receipt.log): Full stdout receipt for `N = 7, 10, 12, 13` and Samoilov `(1, 3)` at `p = 65521, 65519`.
- [`c2_s14_633111_mod251.cpp`](c2_s14_633111_mod251.cpp): Exact streaming mod-251 `S_14` Fourier engine.
- [`s14_633111_mod251_receipt.log`](s14_633111_mod251_receipt.log): Full stdout receipt for `(6,3,3,1,1,1)` (`135/135` irreps, `7385.3s`).
- [`s14_633111_results_135.tar.gz`](s14_633111_results_135.tar.gz): Archived `135` per-irrep `(f, nullity, tr_mat, tr_char)` files.
- [`Makefile`](Makefile): Portable OpenBLAS/OpenMP build rules for both C++ engines.
- [`MANIFEST.sha256`](MANIFEST.sha256): SHA-256 digests for every file in this release package.
