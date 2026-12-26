# Gem 008: Two-Coset Torus-Cubing Lower Bounds for Permutation Arrays `M(q+1, q-3)` and Sporadic `GF(25)` Order-3 Closure

- **ID:** `PRF-008` | **Domain:** Coding Theory / Extremal Combinatorics (Permutation Arrays `M(n, d)`)
- **Lean 4 Kernel Proof:** [`UniversalTorusCubing.lean`](UniversalTorusCubing.lean) (`Init`-only Lean `4.34.0`, `56` theorems, `0 sorry`, `0 warnings`, `0 native_decide`, standard axioms only)
- **Standalone Verifier:** [`verify.py`](verify.py) (zero-flag exact verifier: `MANIFEST.sha256`, `17` prime-power fields, all `18` stored entries, counterexamples, and negative controls)
- **Certificates & Export:** [`certificates/verified_pa_records.json`](certificates/verified_pa_records.json), [`certificates/c10_wall7_summary.json`](certificates/c10_wall7_summary.json), [`exports/records_summary.csv`](exports/records_summary.csv)
- **Audit Summary:** [`AUDIT.md`](AUDIT.md) | **Manifest:** [`MANIFEST.sha256`](MANIFEST.sha256)

---

## Layer 0: Plain English

### 1. The Problem
A permutation array `PA(n, d)` is a set of permutations on `n` symbols with pairwise Hamming distance at least `d`. The function `M(n, d)` denotes the maximum size of such an array.

For any prime power `q`, the group `PGL(2, q)` gives `M(q+1, q-1) >= q^3 - q`. At distance `d = q - 3`, prior permutation rational function (PRf) bounds reach only `T_3(q) = q^3 - q` for odd `q`. For even `q = 2^m`, `T_3(q) = 2q^3 - 2q` is already known.

At distance `d = q - 4`, `arXiv:2003.10072` proves `(3q^3 - q^2 - 2q)/2` for odd `q == 1 (mod 3)`. It proves `2q^3 - q^2 - q` for odd `q == 2 (mod 3)`. Both bounds fall short of `2q^3 - 2q`.

### 2. What We Proved
We prove **2 unifying theorems** and certify **18 explicit entries**, partitioned cleanly as `18 = 6 + 9 + 3`:

- **Theorem 1 (Universal All-Prime-Powers Two-Coset Theorem):** For every prime power `q >= 4`, `M(q+1, q-3) >= 2(q+1)q(q-1) = 2q^3 - 2q`.
  - Branch (1), odd `q == 2 (mod 3)`: `A_q = PGL(2, q) union x^3 * PGL(2, q)`. Coincidence is a nonzero quartic (`cube_mobius_agree_le_4`).
  - Branch (2), odd `q == 1 (mod 3)`: `A_q = PGL(2, q) union R_3 * PGL(2, q)` where `R_3([X:Z]) = [X^3 + 3*alpha*X*Z^2 : 3*X^2*Z + alpha*Z^3]` for any non-square `alpha` in `F_q`. Exact Sylvester resultant is `64 * alpha^3 * Z^9` (`redei_r3_sylvester_resultant_eq`). Coincidence is a nonzero quartic (`redei_r3_mobius_agree_le_4`).
  - Branch (3), `q = 3^m` (`m >= 2`): two-coset Frobenius union `A_q = PGL(2, 3^m) union x^3 * PGL(2, 3^m)` only. Full `PGammaL(2, 81)` contains a pair at distance `72`, so `min_dist <= 72 < 78` (`gf81_sigma2_ten_fixed_points`).
  - Branch (4), `q = 2^m` (`m >= 2`): two-coset Frobenius union `A_q = PGL(2, 2^m) union x^2 * PGL(2, 2^m)` only. Never claim full `PGammaL(2, 2^m)` has `d >= q - 2`: at `q = 16`, `sigma^2(x) = x^4` fixes `5` points, so `min_dist <= 12 < 13` (`gf16_sigma2_five_fixed_points`). The two-coset union gives a nonzero cubic (`sq_mobius_agree_le_3`), so `d >= q - 2 > q - 3`.
  - Branch (4) reproduces the known `T_3(2^m) = 2q^3 - 2q`. Branches (1) and (2) double `T_3(q)` for all odd `q >= 5` not divisible by `3`. They also beat `arXiv:2003.10072` at `d = q - 4` by `+(q^2 - q)` (for `q == 2 mod 3`) and `+(q^3 + q^2 - 2q)/2` (for `q == 1 mod 3`).
- **Theorem 2 (Sporadic `GF(25)` Order-3 Closure):** `q = 25` is the unique prime power with `q + 1 = 26` dividing `3^3 - 1 = 26`. Over `GF(25) = GF(5)[t]/(t^2 - 2)` with `alpha = t`, `R_3^3 = id` on all `26` points (`gf25_r3_order3_eq_id`). By Hamming isometry (`cyclic_order3_coset_distance_reduction`), all three coset pairs in `PGL(2, 25) union R_3 * PGL(2, 25) union R_3^2 * PGL(2, 25)` reduce to `(G, R_3 * G)`. This gives `M(26, 22) >= 46,800` (`+200.0%` over `PGL(2, 25) = 15,600`, `+138.1%` over `PGL(2, 27)` 2-contraction `19,656`).

### Clean Record Partition (`18 = 6 + 9 + 3`)

1. **6 Isolated Computational or Sporadic World Records:**

| Cell | `q` | Group | `r` | New Bound | Prior Baseline | Gain | Exact `d` | Construction |
| :--- | :---: | :--- | :---: | :---: | :---: | :---: | :---: | :--- |
| `M(18,13)` | `17` | `PGL(2,17)` | `9` | **`44,064`** | `29,376` (`1804.08252` T8) | `+50.00%` | `13` | Stabilizer quotient orbit (`[18]`, nonsplit `J`) |
| `M(20,15)` | `19` | `PGL(2,19)` | `10` | **`68,400`** | `20,520` (UT Dallas `20-15.txt`) | `+233.33%` | `15` | Amalgamated dicyclic quotient `Dic_5/<J_ns>` |
| `M(24,19)` | `23` | `PGL(2,23)` | `6` | **`72,864`** | `36,432` (`1804.08252` T8) | `+100.00%` | `19` | Stabilizer quotient orbit (`[12,12]`, nonsplit `J`) |
| `M(26,21)` | `25` | `PGL(2,25)` | `4` | **`62,400`** | `46,800` (`1804.08252` T8) | `+33.33%` | `21` | Stabilizer quotient orbit (`[8,8,8,2]`, split `J`) |
| `M(26,22)` | `25` | `PGL(2,25)` | `3` | **`46,800`** | `15,600` (`T_3(25)`) / `19,656` (2-CT) | `+200.00%` | `22` | Sporadic order-3 Redei R_3 closure (alpha=t) |
| `M(30,25)` | `29` | `PGL(2,29)` | `3` | **`73,080`** | `47,908` (`2003.10072` `q-4`) | `+52.54%` | `25` | Stabilizer quotient orbit (`[6^5]`, nonsplit `J`) |

2. **9 Dual-Verified Large-`q` Universal Theorem Witnesses:**

| Cell (`d=q-4` / `q-3`) | `q` | Branch | New Bound | `DCC 2022` `q-4` | Gain vs `q-4` | Gain vs `T_3(q)` | Exact `d` |
| :--- | :---: | :--- | :---: | :---: | :---: | :---: | :---: |
| `M(48,43/44)` | `47` | `(1)` `x^3` | **`207,552`** | `205,390` | `+1.05%` | `+100.00%` | `44` |
| `M(50,45/46)` | `49` | `(2)` `R_3` (`a=9`) | **`235,200`** | `175,224` | `+34.23%` | `+100.00%` | `46` |
| `M(54,49/50)` | `53` | `(1)` `x^3` | **`297,648`** | `294,892` | `+0.93%` | `+100.00%` | `50` |
| `M(60,55/56)` | `59` | `(1)` `x^3` | **`410,640`** | `407,218` | `+0.84%` | `+100.00%` | `56` |
| `M(62,57/58)` | `61` | `(2)` `R_3` (`a=2`) | **`453,840`** | `338,550` | `+34.05%` | `+100.00%` | `58` |
| `M(68,63/64)` | `67` | `(2)` `R_3` (`a=2`) | **`601,392`** | `448,833` | `+33.99%` | `+100.00%` | `64` |
| `M(72,67/68)` | `71` | `(1)` `x^3` | **`715,680`** | `710,710` | `+0.70%` | `+100.00%` | `68` |
| `M(74,69/70)` | `73` | `(2)` `R_3` (`a=5`) | **`777,888`** | `580,788` | `+33.94%` | `+100.00%` | `70` |
| `M(80,75/76)` | `79` | `(2)` `R_3` (`a=3`) | **`985,920`** | `736,359` | `+33.89%` | `+100.00%` | `76` |

3. **3 Subsumed Harvest Entries (Upgraded to `d = q - 3` by Theorem 1):**
   - `M(38,33) >= 101,232` (`r=2`, vs `75,258`): upgraded to `M(38,34) >= 101,232` by Branch (2) `R_3`.
   - `M(42,37) >= 137,760` (`r=2`, vs `136,120`): upgraded to `M(42,38) >= 137,760` by Branch (1) `x^3`.
   - `M(44,39) >= 158,928` (`r=2`, vs `118,293`): upgraded to `M(44,40) >= 158,928` by Branch (2) `R_3`.

4. **Retraction, Classical Exclusion, and Structural Walls:**
   - **1 Honest Retraction:** A former lower-bound claim `M(30,24) >= 316,680` beat `arXiv:1804.08252` Table 8 (`292,320`), but `arXiv:2003.10072` Theorem `thm:M(q+1,q-5)formulas` yields `10,620,960`. It is retracted.
   - **1 Classical Exclusion:** The lower bound `M(28,24) >= 58,968` from `PGammaL(2,27)` belongs to Bereg, Levy, and Sudborough (2018), not to this bundle.
   - **7 Structural Walls:** Documented in [`AUDIT.md`](AUDIT.md) and [`certificates/c10_wall7_summary.json`](certificates/c10_wall7_summary.json).

### 3. Real-World Use
- **Permutation-code table maintainers** can verify all `18` entries and import [`exports/records_summary.csv`](exports/records_summary.csv) directly.
- **Power-line communication and rank-modulation engineers** get explicit larger constant-length codebooks at distances `q - 3` through `q - 5`.
- **Algebraic combinatorics researchers** get a zero-trust Lean 4 coincidence framework, a `17`-field verifier, and `7` documented structural obstructions.

---

## Layer 1: Prior Art Split & Exact Scope Caveats

### Credited Prior Art
- **Bereg, Levy, and Sudborough (Des. Codes Cryptogr. 86(5), 2018; `arXiv:1511.04494`):** Group coset method and classical `PGammaL(2, q)` bounds, including `M(28, 24) >= 58,968`.
- **Bereg, Miller, Mojica, Morales, and Sudborough (`arXiv:1804.03768`):** Single contraction lower bounds on `AGL(1, q)`, `PGL(2, q)`, and Mathieu groups.
- **Bereg, Mojica, Morales, and Sudborough (`arXiv:1804.08252`):** Partition and extension plus Table 8 integer-programming coset baselines (`M(18,13)`, `M(24,19)`, `M(26,21)`).
- **Bereg, Malouf, Morales, Stanley, and Sudborough (Des. Codes Cryptogr., 2022; `arXiv:2003.10072`):** PRf bounds giving `T_3(q) = q^3 - q` for odd `q`, `T_3(2^m) = 2q^3 - 2q`, and Theorem `thm:M(q+1,q-4)formulas` (`(3q^3 - q^2 - 2q)/2` for odd `q == 1 mod 3`; `2q^3 - q^2 - q` for odd `q == 2 mod 3`).
- **Ding and Zieve (Acta Arith. 202, 2022, `arXiv:2010.15657`; `arXiv:2305.06322`):** Classification of low-degree PRfs and generalized Redei functions under `PGL`-equivalence. They do not adjoin a single `R_3 * PGL(2, q)` or `x^3 * PGL(2, q)` coset to `PGL(2, q)` at `d = q - 3`.
- **Amarra, Briones, and Loquias (J. Algebraic Comb., 2023; `arXiv:2109.13585`):** Multiple contractions, giving `M(26, 22) >= 19,656` from `PGL(2, 27)` 2-contraction.
- **Maleki and Razafimahatratra (`arXiv:2402.17687`):** Intersecting sets in `GammaL(2, q)`.

### New Results vs. Existing Bounds
- **Doubles `T_3(q)` for all odd `q >= 5` with `3` not dividing `q`:** `2q^3 - 2q` vs `q^3 - q` at `d = q - 3`.
- **Beats `arXiv:2003.10072` at `d = q - 4` for all odd `q >= 5` with `3` not dividing `q`:** `+34%` asymptotically for `q == 1 (mod 3)`, and `+(q^2 - q)` for `q == 2 (mod 3)`.
- **Does not claim improvement for `q = 2^m` or `PGammaL(2, 27)`:** At `q = 2^m`, `T_3(2^m) = 2q^3 - 2q` is already known, and `arXiv:2003.10072` achieves larger bounds at `d = q - 4`. At `q = 3^m` (`m >= 2`), Branch (3) beats `thm:M(q+1,q-4)formulas` (`3(q^3 - q)/2`), while `PGammaL(2, 27)` already gives `58,968` at `q = 27`.
- **Sporadic `M(26, 22) >= 46,800`:** Beats both `T_3(25) = 15,600` (`+200.0%`) and `PGL(2, 27)` 2-contraction `19,656` (`+138.1%`).

### Exact Scope & Trust Boundary
1. **Lean 4 kernel (`UniversalTorusCubing.lean`):** Proves `poly_roots_le_deg`, `mobius_distinct_agree_le_2`, `cube_mobius_agree_le_4`, `sq_mobius_agree_le_3`, `redei_r3_bezout_identity`, `redei_r3_sylvester_resultant_eq`, `redei_r3_norm1_torus_cubing`, `redei_r3_mobius_agree_le_4`, `not_mobius_of_agree_le_4`, `cyclic_order3_coset_distance_reduction`, `gf25_alpha5_nonsquare`, `gf25_r3_bijection`, `gf25_r3_order3_eq_id`, `gf16_sigma2_five_fixed_points`, and `gf81_sigma2_ten_fixed_points`.
2. **Python verifier (`verify.py`):** Checks all `17` prime powers and all `18` stored coset certificates against every element of `PGL(2, q)`. It also checks `DCC 2022` formula baselines (fixing `q = 73` and `q = 79`), `MANIFEST.sha256`, and `4` negative controls.
3. **Bijectivity premise for large `q`:** `UniversalTorusCubing.lean` proves the coincidence bounds for all fields and `R_3^3 = id` on `GF(25)`. Bijectivity of `x^3` (`gcd(3, q-1) = 1`) and `R_3` (`gcd(3, q+1) = 1`) follows from classical cyclic-group theory. `verify.py` checks bijectivity on all `17` fields.

---

## Layer 2: Independent Audit Summary

See [`AUDIT.md`](AUDIT.md) for full algebraic proofs, baseline audit corrections, retraction, classical exclusion, the `7` structural walls, and negative controls.

---

## Layer 3: How to Verify Every Claim

Run the single-gem zero-trust check (Lean 4 kernel + `#print axioms` + `verify.py` + `MANIFEST.sha256`):
```bash
python3 verify_all.py --gem PRF-008
```

Or run the standalone zero-flag verifier directly:
```bash
python3 gems/008_permutation_arrays_mnd/verify.py
```
