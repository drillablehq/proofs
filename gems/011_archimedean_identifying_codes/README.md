# Archimedean Grids Identifying-Code Certificates (`archimedean_idcodes_v1`)

**Attribution:** Drillable (AI-Assisted Research Report)
**Target:** Rudini M. Sampaio, *Identifying codes of Archimedean grids*, `arXiv:2610.32192v4` (19 Nov 2026)

## 1. Summary

This bundle contains exact rational discharging certificates, periodic identifying-code witnesses, a pure-kernel Lean 4 proof, and a standalone verifier.
All checks run directly on unbounded infinite Bravais lattices without finite-torus wraparound.
Every rational certificate passes zero-float `fractions.Fraction` replay (or zero-float `int64_t` 6-step cyclic DP for `4.6.12`).

| Grid | Sampaio (19 Nov 2026) | Certified Result | Gap Closed | Verification Layer |
| :--- | :--- | :--- | :--- | :--- |
| `3.4.6.4` (rhombitrihexagonal) | `[1/3, 11/30]` | `d*(3.4.6.4) = 11/30` | `100.0%` | Lean `4.34.0` (`periodicCode_isIdentifyingCode`, `every_vertex_charge_ge_22`, `finite_region_density_bound`, `boxN_density_lower_bound`) + Python verifier (`199` rules, `Q = 60`) |
| `3^2.4.3.4` (snub square) | `[2/7, 9/28]` | `7/22 <= d*(3^2.4.3.4) <= 9/28` | `90.9%` | Python exact `Fraction` verifier (`674` exact `QQ` rules, `101,217` patterns) |
| `4.6.12` (truncated trihexagonal) | `[3/7, 13/30]` | `89/207 <= d*(4.6.12) <= 13/30` | `29.0%` | Python + C++17 64-bit integer cyclic DP (`81` rules, `Q = 89,424`, `5.2 KB`) |
| `6^3` (hexagonal benchmark) | `[5/12, 53/126]` | `d*(6^3) >= 17/41` | Benchmark | Python exact `Fraction` verifier (`975` rules, `217,771` patterns) |

Note on `6^3`: the automated `B_3` certificate (`17/41`) beats Cranston-Yu (2009) `12/29` but stays below Cukierman-Yu (2013) `5/12`.

## 2. Prior-Art Calibration

This report compares directly against Sampaio (`arXiv:2610.32192v4`, 19 Nov 2026).
Automated prior-art checks also surfaced concurrent 2026 computer-assisted results:
- **TimurAutomation / Bakhodirkhodzhaev (`identifying-codes-archimedean`, GitHub; Zenodo `10.5281/zenodo.24652309`, 13 Dec 2026):** reports `11/30` on `3.4.6.4` and `3183418181817/10000000000000` (`> 7/22`) on `3^2.4.3.4`. It also reports `3560438128069/8276688000000` (`> 89/207`) on `4.6.12` and `41094989009/98155651209` (`> 5/12`) on `6^3`.
- **Yasuhito Tsujimura:** *Density bounds for identifying codes in the hexagonal and truncated trihexagonal grids*, reporting `[1829/4263, 45/104]` on `4.6.12` and `> 18/43` on `6^3`.

We make no global priority claim over concurrent 2026 preprints or repositories.
This bundle provides independent, compact, zero-float exact certificates and a pure-kernel Lean 4 proof of Theorem 1.
In particular, `truncated_trihex_4.6.12_QQ_EXACT_89_207.json` is `5.2 KB` with only `81` nonzero rational entries (`Q = 89,424`).

## 3. Exact Trust Boundary

1. **Lean 4.34.0 Pure-Kernel Proof (`Rhombitrihexagonal11_30.lean`, Theorem 1 only):**
   - Imports zero external libraries (`Init`-only, zero Mathlib).
   - Compiles with `0` errors, `0` warnings, `0` `sorry`, `0` `admit`, `0` `native_decide`, and `0` custom axioms.
   - All `44` public theorems (and `73` private helpers) depend only on standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
   - Proves infinite-grid 4-regularity, edge involution, symmetry, and Cayley group action (`nbrs3464_len`, `nbrAt_revEdge`, `nbrs3464_symm`, `fromRoot_comp`, `fromRoot_nbrAt`).
   - Proves upper bound over all of `V3464`: `periodicCode_isIdentifyingCode` and `periodicCode_strip30_count` (`11` codewords per `30`-vertex strip).
   - Proves exact global discharging antisymmetry and bounds (`dirFlow60_antisym`, `dirFlow60_bounds`).
   - Proves all `6,016` valid `B_2` patterns achieve `localCharge60 >= 22` by pure kernel `decide` (`countValidB2_eq`, `all_valid_ge_22`).
   - Bridges `IsIdentifyingCode C` directly to `every_vertex_charge_ge_22` (`globalCharge60 C v >= 22` for every vertex `v`).
   - Proves exact finite-region telescoping (`internalFlow60_eq_zero`, `finite_region_density_bound`) and the box density lower bound `boxN_density_lower_bound`: `132 * N^2 <= 60 * |boxN N cap C| + 2688 * N` for all `N : Nat` (`|boxN N| = 6 * N^2`, density `>= 11/30 - 112 / (15 * N)`).
   - **Lean vs. manuscript scope:** Lean proves exact integer inequalities over `Int` and `Nat` (no Mathlib `Real` or `limsup`). Passing to the real asymptotic limit `d*(3.4.6.4) = 11/30` on graph balls or boxes uses the manuscript slow-growth argument.
2. **Standalone Python + C++17 Verifier (`verify_all_archimedean_standalone.py`, Theorems 1 to 4):**
   - Uses only the Python standard library and compiles an inline C++17 `int64_t` DP program for `4.6.12`.
   - Uses explicit `if not ...: raise RuntimeError(...)` checks so `python3 -I -O` never strips checks.
   - Replays `3.4.6.4` at all `6` root types (`6,016` patterns), `3^2.4.3.4` (`101,217` patterns), and `6^3` (`217,771` patterns) in exact `Fraction` arithmetic.
   - Verifies unwrapped infinite-grid periodic witnesses and exact global charge conservation on `3.4.6.4` (`sum = 11`) and `3^2.4.3.4` (`sum = 18`).
   - Verifies `4.6.12` conservation on three periodic random colorings (`(3,3)`, `(4,5)`, `(5,2)`) plus exact analytic conservation (see `AUDIT.md`).
   - Runs zero-float `int64_t` 6-step cyclic DP over `2,566` states and `112,554` transitions covering all `2^36` closed 12-gon ring assignments.
3. **Out-of-Bundle Auxiliary Logs:**
   - Reported CaDiCaL SAT sweeps (`309` UNSAT lattice bases for `3^2.4.3.4` and `35` for `4.6.12`) and `5` classical control runs are not re-executed here.

## 4. Quick Verification

Run all three commands from this directory (zero flags required):

```bash
python3 -I -O verify_all_archimedean_standalone.py
lean Rhombitrihexagonal11_30.lean
shasum -a 256 -c MANIFEST.sha256
```

Requires Python 3.10+, a C++17 compiler (`clang++` or `g++`), and Lean `4.34.0` for the `.lean` file.

## 5. Files

- `Rhombitrihexagonal11_30.lean`: Pure-kernel Lean `4.34.0` proof of Theorem 1 (`44` public theorems, `0 native_decide`).
- `verify_all_archimedean_standalone.py`: Torus-free zero-dependency verifier for Theorems 1 to 4.
- `rhombitrihex_3.4.6.4_exact_11_30.json`: `199` integer discharging rules (`Q = 60`).
- `witness_3_4_6_4_11_30.json`: `30`-vertex `11/30` periodic code (`[5, 1, 1]` Hermite normal form).
- `snub_square_3^2.4.3.4_QQ_EXACT_7_22.json`: `674` exact `QQ` rules (`25`-digit LCM denominator).
- `witness_3_2_4_3_4_9_28.json`: `56`-vertex `9/28` periodic code (`[14, 7, 1]` Hermite normal form).
- `truncated_trihex_4.6.12_QQ_EXACT_89_207.json`: `81` exact rules (`Q = 89,424`, `5.2 KB`).
- `hexagonal_6^3_QQ_EXACT_17_41.json`: `975` exact `QQ` rules (`lcm = 8,567,576,639,244`).
- `AUDIT.md`: Verification audit, Lean axiom trace, and `int64_t` overflow margin.
- `MANIFEST.sha256`: SHA-256 digests for all bundle files.
