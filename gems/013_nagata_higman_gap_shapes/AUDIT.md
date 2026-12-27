# Independent Verification and Audit Summary (Nagata-Higman Gap Shapes)

**Attribution:** Drillable (AI-Assisted Research Report)
**Status:** Ready for review; Lean `4.34.0` core, five-suite Python verifier, and exact C++ Fourier receipts pass with zero errors.

## 1. Mathematical Audit Clarifications Integrated

This release incorporates five precision clarifications identified during pre-release mathematical review of `THEOREM_SUMMARY.md`:

1. **Citation separation (`arXiv:2611.26641` vs `Zenodo:24488431`):** Goel's concise paper (`arXiv:2611.26641`) points to the expanded paper `Zenodo:24488431` (v1.96, Nov 2026). Conjecture 11.6, Proposition 11.12, and Remark 11.13(3) live in `Zenodo:24488431`.
2. **Lemma 2 bi-degree and perturbation precision:** Every element of `M_{k,l}(Lambda)` has diagonal blocks in bi-degree `(0, 0)` and off-diagonal blocks in `(1, 0)`. The universal ring `U` is free over `Q[U, V]`, which contains the domain `R_0`, so `U` is torsion-free over `R_0`. Conjugation by `T = I + S` preserves that supermatrix grading. Thus every composite transition matrix entering and leaving the odd block `B_-` stays strictly in `(0, 0)`. The perturbation cancellation left-multiplies the `theta_0` term by `C_-^{2p+1}`, matching `ma_perturbation_cancellation` in Lean.
3. **Lemma 3 torus weight and restriction:** The proof writes Macdonald's torus inner product weight `|Delta|^4` explicitly for `alpha = 1/2`. It compares `s_nu` in symmetric functions over infinitely many variables before restricting to `d` variables.
4. **Lemma 4 block-path indexing:** Because repeated `(1 | 1)` blocks are killed first, `j -> r_j` is injective on `S^c`. The proof writes `B_{r_j}^{t_j}` and notes that intermediate `B_-^{e_gamma}` powers stay inside the central matrix `M`.
5. **Lemma 5 derivative and Mason-Stothers edge cases:** The proof checks `d/dz_k h_b(z_1,...,z_{r'}) = h_{b-1}(z_1,...,z_{r'}, z_k)` directly. It also verifies coprimality, `deg A >= 2` (not all constant), and the trivial `r = 1` case.

## 2. Lean 4.34.0 Pure-Kernel Audit (`NagataHigmanGapShapes.lean`)

- **Compiler:** Lean `4.34.0`, `Init`-only (zero Mathlib, zero external dependencies).
- **Scale:** `1,778` lines, `78` total theorems and lemmas, `17` `#print axioms` headline checks plus `samoilov_1_3_is_13`.
- **Hygiene:** `0` errors, `0` warnings, `0` `sorry`, `0` `admit`, `0` `native_decide`, `0` `ofReduceBool`, and `0` custom axioms.
- **Axioms:** Every theorem depends only on `[propext]` or `[propext, Quot.sound]`. Zero theorems use `Classical.choice`.
- **Scope:** Lean certifies the `M_{1,1}(Lambda)` double commutator, `ConcreteBiGraded` non-vacuity, `g_{a,b}` summation-by-parts, `M_a(F)` perturbation cancellation, Pigeonhole and Samoilov degree accounting, and the `StarTree` engine. The remaining analytic steps appear in `THEOREM_SUMMARY.md`.

## 3. Exact C++ Computation Audit

- **`c1a_fourier_samoilov_and_conj11_6.cpp` (`S_11`, `S_12`):** Uses two independent primes `65521` and `65519`, both strictly greater than `13`. Young's seminormal denominators divide `12!`, so matrices stay p-integral. Controls reproduce Goel Remark 11.13(2) values `315` (`N = 7`) and `4614` (`N = 10`). See `c1a_samoilov_and_conj11_6_receipt.log` for full output (`517`, `0`, and `0` across all `3` shapes containing `(4,4,2,2)`).
- **`c2_s14_633111_mod251.cpp` (`S_14`, `N = 15`, `(6,3,3,1,1,1)`):** Uses prime `p = 251 > 15`. Young's seminormal denominators divide `13!`, so `det in Z_{(251)}`. Centered residues lie in `[-125, 125]` with block size `B = 512`, giving `L1 <= 8,000,000 < 2^23` for bit-exact float32 `cblas_sgemm`.
- **Archive cross-check (`s14_633111_results_135.tar.gz`):** `135` files (`p(14) = 135`), Burnside sum `sum (f^alpha)^2 = 87,178,291,200 = 14!`, maximum `f^alpha = 69,498`, `0/135` nullities, `135/135` exact Murnaghan-Nakayama trace matches, and `14/14` zero coset sums in `s14_633111_mod251_receipt.log`.
- **Controls inside `s14_633111_mod251_receipt.log`:** `N = 7` gives `315`, `N = 12` gives `517`, and mod-251 extra nullities at `N = 10` (`+642`) and `N = 13` (`+12012`) are explicitly logged. Note that mod-251 extra nullity can only increase nullity; zero nullity at `N = 15` therefore proves zero nullity over `Q`.

## 4. Auxiliary Symbolic Audit Summary

An independent multi-model symbolic audit checked two sub-ingredients before packaging:

- **Dyson/Vandermonde socle coefficient (`r = 2..6`):** Exhaustively verified `[(z_1...z_r)^{r-1}](Delta^2) = (-1)^{r(r-1)/2} r! != 0`. This verifies one finite sign/normalization step, not Theorems 1 to 3.
- **Euler-derivation ideal regularity check:** Symbolically verified `Delta_2^2 f_j in I_a` for small `a` and bounded `r = 2` tests. The general proof for all `r >= 2` and `a >= r` resides in `THEOREM_SUMMARY.md` Lemma 5.

Internal audit JSON transcripts stay outside this public bundle to avoid exposing private paths or cost telemetry.

## 5. Excluded Prior-Art Claims and Open Scope

- **Excluded:** `d(5) = 15` (`Zenodo:24911129`, 2026) and `d(n) < 4n^2/5` or `d(6)` upper bounds (`Zenodo:25552930`, `Zenodo:25552931`, 2026) are not claimed here.
- **Open:** The negative ("only if") direction of Conjecture 11.6 for general `N >= 16` remains open. All `27/27` self-conjugate shapes of size `N <= 15` are settled.

## 6. Artifact Integrity

Check `MANIFEST.sha256` for the exact SHA-256 digest of every file in this release package.
