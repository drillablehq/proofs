# Independent Audit Summary: `PRF-008` (Permutation Arrays `M(q+1, q-3)` & Sporadic `GF(25)` Closure)

## 1. Self-Contained Lean 4 Kernel Proof (`UniversalTorusCubing.lean`)
- **Toolchain and trust base:** Pure `Init`-only Lean `4.34.0` (`1,189` lines, `56` theorems). Zero Mathlib, `0 sorry`, `0 admit`, `0 native_decide`, `0 ofReduceBool`, `0 custom axioms`, `0 warnings`, and `0 set_option` overrides.
- **Section 1 (lines `24-158`):** Abstract `FieldData` structure with local `Std.Associative` and `Std.Commutative` instances and cancellation lemmas.
- **Section 2 (lines `159-307`):** Exact Horner synthetic division (`hornerDiv_spec`) and universal root bound `poly_roots_le_deg` over any field.
- **Section 3 (lines `308-572`):** Projective line `P1`, `Mobius` evaluation, cross-multiplication identity, and `mobius_distinct_agree_le_2` (internal distance `>= q - 1`).
- **Section 4 (lines `573-958`):**
  - `cube_mobius_agree_le_4`: Covers Branch (1) (`q == 2 mod 3`) and Branch (3) (`q = 3^m`).
  - `sq_mobius_agree_le_3`: Covers Branch (4) (`q = 2^m`, two-coset Frobenius union only, `d = q - 2`).
  - `redei_r3_bezout_identity` and `redei_r3_no_common_zero`: Proves `gcd(X^3 + 3*alpha*X, 3*X^2 + alpha) = 1` for `char != 2` and `alpha != 0`.
  - `redei_r3_sylvester_resultant_eq`: Proves `sylvesterDet5 1 0 (3*a*Z^2) 0 (3*Z) 0 (a*Z^3) = 64 * a^3 * Z^9` over `Int`.
  - `redei_r3_norm1_torus_cubing`: Proves the quadratic-algebra coordinate identity `(X + Z*t)^3 = (X^3 + 3*alpha*X*Z^2) + (3*X^2*Z + alpha*Z^3)*t` for `t^2 = alpha`.
  - `redei_r3_mobius_agree_le_4`: Covers Branch (2) (odd `q == 1 mod 3`, `char != 2`, `alpha != 0`).
  - `not_mobius_of_agree_le_4`: Any map agreeing with every Mobius map at `<= 4` points is outside `PGL(2, q)` for `q >= 4`.
- **Section 5 (lines `959-1099`):** `hammingDist_comp_left`, `hammingDist_comp_right_perm`, and `cyclic_order3_coset_distance_reduction`.
- **Section 6 (lines `1100-1189`):** Concrete `decide` proofs for `gf25_alpha5_nonsquare`, `gf25_r3_bijection`, `gf25_r3_order3_eq_id`, `gf16_sigma2_five_fixed_points`, and `gf81_sigma2_ten_fixed_points`.

## 2. Complete Algebraic Proof Details

### 2.1 Branch (2): Nonsplit Norm-1 Torus Redei Map `R_3` (`q` odd, `q == 1 mod 3`)
Let `alpha` be a quadratic non-residue in `F_q` (`q` odd, `q == 1 mod 3`, so `char(F_q) != 2, 3`). Write `F_{q^2} = F_q[t]/(t^2 - alpha)`.

Define `F(X, Z) = X^3 + 3*alpha*X*Z^2` and `G(X, Z) = 3*X^2*Z + alpha*Z^3`. By the quadratic-algebra coordinate identity `redei_r3_norm1_torus_cubing`, `(X + Z*t)^3 = F(X, Z) + G(X, Z)*t`.

Thus, by classical cyclic-group theory outside the Lean file, `R_3([X:Z]) = [F(X, Z) : G(X, Z)]` is conjugate to cubing on `F_{q^2}^* / F_q^*`, which has order `q + 1`. Because `q == 1 (mod 3)`, `gcd(3, q + 1) = 1`. Therefore `R_3` is a bijection on `P^1(F_q)`.

**Projective well-definedness:** The homogeneous 5x5 Sylvester resultant satisfies `Res_X(F(X, Z), G(X, Z)) = 64 * alpha^3 * Z^9`. At `Z = 1`, `Res_X(X^3 + 3*alpha*X, 3*X^2 + alpha) = 64 * alpha^3 != 0`. Equivalently, the affine Bezout identity `(-9*X)*(X^3 + 3*alpha*X) + (3*X^2 + 8*alpha)*(3*X^2 + alpha) = 8*alpha^2 != 0` rules out common roots. At `Z = 0`, `F(X, 0) = X^3 = 0` forces `X = 0`. Thus `R_3` has no common projective zeros.

**Coincidence quartic:** For any Mobius map `h([X:Z]) = [a*X + b*Z : c*X + d*Z]` with `a*d - b*c != 0`, coincidence is `P(X) = (c*X + d)*(X^3 + 3*alpha*X) - (a*X + b)*(3*X^2 + alpha) = 0`. If `c != 0`, the `X^4` coefficient is `c != 0` and `h(inf) != inf`, giving at most `4` roots. If `c = 0`, then `d != 0`. If `d - 3*a = 0` and `3*d*alpha - a*alpha = 0`, then `8*a*alpha = 0`. Since `char != 2` and `alpha != 0`, `a = 0` and `d = 0`, contradiction. So `P(X)` is nonzero of degree at most `3`, giving at most `3 + 1 = 4` roots including `inf`.

### 2.2 Branches (3) and (4): Two-Coset Frobenius Unions Only
- **Branch (4), `q = 2^m` (`m >= 2`):** Use only `A_q = PGL(2, 2^m) union sigma * PGL(2, 2^m)` where `sigma(x) = x^2`. Do not claim full `PGammaL(2, 2^m)` achieves `d >= q - 2`. At `q = 16`, `sigma^2(x) = x^4` fixes `{0, 1, 6, 7, inf}` (`5` points, so `min_dist <= 12 < 13`). For the two-coset union, coincidence is a nonzero degree-`<= 3` polynomial, giving `d >= q - 2 > q - 3` and size `2(q^3 - q)`.
- **Branch (3), `q = 3^m` (`m >= 2`):** Use only `A_q = PGL(2, 3^m) union x^3 * PGL(2, 3^m)`. At `q = 81`, `sigma^2(x) = x^9` fixes `GF(9) union {inf}` (`10` points, so `min_dist <= 72 < 78`). The two-coset union gives `d >= q - 3` and size `2(q^3 - q)`.

### 2.3 Sporadic `GF(25)` Order-3 Closure (`M(26, 22) >= 46,800`)
Over `GF(25) = GF(5)[t]/(t^2 - 2)` with `alpha = t` (encoded as `5`), `q + 1 = 26` divides `3^3 - 1 = 26`. Therefore `R_3^3 = id` on `P^1(GF(25))`.

Write `G = PGL(2, 25)` and `A_{25} = G union R_3 * G union R_3^2 * G`. Since `R_3` is a bijection on `26` points, left multiplication by `R_3` or `R_3^2` preserves Hamming distance:
- Pair `(G, R_3 * G)`: `d(h_1, R_3 * h_2) = d(h_1 * h_2^{-1}, R_3) >= 22`.
- Pair `(G, R_3^2 * G)`: Left-multiply by `R_3` to get `(R_3 * G, R_3^3 * G) = (R_3 * G, G)`. Distance is `>= 22`.
- Pair `(R_3 * G, R_3^2 * G)`: Left-multiply by `R_3^2 = R_3^{-1}` to get `(G, R_3 * G)`. Distance is `>= 22`.

Hence all three distinct coset pairs have exact minimum distance `22`, giving `3 * 15,600 = 46,800`. This triples `T_3(25) = 15,600` (`+200.0%`) and exceeds `PGL(2, 27)` 2-contraction `19,656` (`+138.1%`).

## 3. Seventeen-Field Exhaustive Verification (`verify.py`)
`verify.py` enumerates every Mobius map in `PGL(2, q)` (`|PGL(2, q)| = (q+1)q(q-1)`, zero sampling) across all `17` prime powers:
- Branch (1) (`x^3`, odd `q == 2 mod 3`): `q in {5, 11, 17, 23, 29}` (`5` fields, `min_dist = q - 3`).
- Branch (2) (`R_3`, odd `q == 1 mod 3`): `q in {7, 13, 19, 25, 31, 49}` (`6` fields, `min_dist = q - 3`).
- Branch (3) (`x^3`, `q = 3^m` 2-coset): `q in {9, 27, 81}` (`3` fields, `min_dist = q - 3`).
- Branch (4) (`x^2`, `q = 2^m` 2-coset): `q in {4, 8, 16}` (`3` fields, `min_dist = q - 2`).

In addition, `verify.py` checks all `18` stored entries in `certificates/verified_pa_records.json` (including `q = 47, 53, 59, 61, 67, 71, 73, 79`), CSV parity, and `MANIFEST.sha256`.

## 4. Literature Baseline Corrections, Retraction, and Classical Exclusion
- **`DCC 2022` formula audit fixes (`q = 73` and `q = 79`):** Theorem `thm:M(q+1,q-4)formulas` of `arXiv:2003.10072` states `(3q^3 - q^2 - 2q)/2` for odd `q == 1 (mod 3)`. Preliminary log notes listed `580,860` (`q = 73`) and `736,438` (`q = 79`). Exact formula evaluation gives `580,788` (delta `-72`) and `736,359` (delta `-79`). This bundle uses the exact formula values `580,788` and `736,359`.
- **Retraction (`M(30, 24)`):** An earlier run found `M(30, 24) >= 316,680`, beating `arXiv:1804.08252` Table 8 (`292,320`). Theorem `thm:M(q+1,q-5)formulas` in `arXiv:2003.10072` gives `10,620,960` (`O(q^5)` PRfs). We retract `M(30, 24)`.
- **Classical Exclusion (`M(28, 24)`):** `PGammaL(2, 27)` gives `M(28, 24) >= 58,968`. This is a classical result of Bereg, Levy, and Sudborough (2018), excluded from our new claims.
- **Contraction check (`18/18` entries):** Checking `PGL(2, q+k)` and `PGammaL(2, q+k)` under multiple contractions (`d_hi - 2k >= d`) confirms every bound strictly beats those contractions. For `M(26, 22)`, `PGL(2, 27)` 2-contraction gives `19,656 < 46,800`.

## 5. Seven Logged Structural Walls (`certificates/c10_wall7_summary.json`)

| Wall | Identifier | Quantitative Evidence |
| :---: | :--- | :--- |
| `W1` | `SINGLE_GENERATOR_ORDER3_PLATEAU_M20_16` | `g^3=id` (`414M` moves), `g^3=J_ns` (`262M`), and `C18/C6_sp` (`142M`) stalled at `best_E = 10..12` on `M(20,16)`. |
| `W2` | `FREE_COSET_UNSTRUCTURED_GLASSY_BARRIER` | `2.93B` exact free-coset moves across `6` cells (`840 s`) yielded `0/6` improvements. |
| `W3` | `RANDOM_DOUBLE_COSET_POOL_SPARSE_CLIQUE_CEILING` | `1.26M` valid left cosets (`93.45 s`): exact `BBMC` max-clique proved `0/6` improvements (`0.00%-1.83%` density on tight cells). |
| `W4` | `DISJOINT_NONCYCLIC_INVOLUTION_COLLISION_PENALTY` | `15` disjoint non-cyclic subgroups (`957M` moves, `860 s`): `0/6` hits, monotonic penalty per exterior involution (`Q8 < D4 < C2^3`). |
| `W5` | `OVERSIZED_CAYLEY_COCLIQUE_DILUTION_CEILING` | `10` oversized affine scaffolds (`|K| = 25..253`, `235.6M` evals, `725 s`): `0/6` improvements (`omega = 1..8`). |
| `W6` | `LARGE_Q_UNCONSTRAINED_R2_SA_DOMINATED_BY_CENTRALIZER` | Unconstrained `r=2` SA on `q = 47..71` (`560M` moves, `616 s`): `0/7` hits, worse `best_E` than centralizer SA on every row. |
| `W7` | `LARGE_Q_TORUS_TRANSLATE_AND_PSL_CLIQUE_R2_CEILING` | Exhaustive double-coset translates and exact `PSL(2,q)` half-coset max-clique capped at `4` `PSL`-cosets (`2*|PGL|`) on all `6` tested rows `q in {37,41,47,49,53,61}`. Braid-closed `S_3` quotienting (`61.8M` moves) gave `0/5` hits on `q = 29..49`. |

## 6. Negative Controls (`verify.py`)
1. `GF(25)` `R_3` with quadratic residue `alpha = 4` fails bijectivity (`< 26` distinct images).
2. `GF(16)` `sigma^2(x) = x^4` fails distance `d = 13` (`max_fix = 5`).
3. `GF(25)` `R_3` fails distance `d = 23` (exact `min_dist = 22`).
4. A corrupted non-bijection fails closed with `AssertionError`.

## 7. Prior-Art Note
A prior-art search covered `arXiv:1511.04494`, `1804.03768`, `1804.08252`, `2003.10072`, `2010.15657`, `2109.13585`, `2305.06322`, and `2402.17687`. It found zero collisions with Branches (1) and (2) at `d = q - 3` or with `M(26, 22) >= 46,800`. Branch (4) (`q = 2^m`) matches known `T_3(2^m) = 2q^3 - 2q` and is included only to close all prime powers cleanly.
