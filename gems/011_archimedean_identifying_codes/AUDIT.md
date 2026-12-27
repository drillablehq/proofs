# Independent Verification and Audit Summary (`archimedean_idcodes_v1`)

**Attribution:** Drillable (AI-Assisted Research Report)
**Verdict:** Zero fatal mathematical flaws found; four audit tightenings integrated (`P1` to `P4`), plus pure-kernel Lean 4 upgrade.

## 1. Hostile-Audit Checks Integrated

- **P1 (Infinite-cover symmetry and face invariants):** Eliminated all finite-torus embeddings from `verify_all_archimedean_standalone.py`. Every ball `B_R(v)`, overlap `W(u, v)`, and graph distance runs on unbounded `Z^2 x {0, ..., m-1}`. Checked undirected symmetry, degree, triangles, and chordless 4-cycles across all `6` roots of `3.4.6.4`, `4` of `3^2.4.3.4`, `2` of `6^3`, and `12` orbits of `4.6.12`.
- **P2 (Unwrapped periodic witnesses and global conservation):** Replayed both periodic codes on unbounded integer coordinates. On `3.4.6.4`, the `30`-vertex code has `11` codewords, `sum(chg) = 11`, and `min = max = 11/30`. On `3^2.4.3.4`, the `56`-vertex code has `18` codewords, `sum(chg) = 18`, and `min = 7/22`.
- **P3 (Multi-root pattern coverage):** Verified identical `(ball_size, inner, |Omega|)` across all root types (`(13, 5, 6016)`, `(17, 6, 101217)`, `(19, 10, 217771)`). Replayed the `3.4.6.4` discharging proof at all `6` root types independently.
- **P4 (Strict zero-float JSON integrity and `-O` safety):** `load_strict_rational_rules` rejects duplicate JSON keys and any floating-point value. Every check raises `RuntimeError` explicitly rather than using `assert`, so `python3 -I -O` retains 100% of checks.

## 2. Pure-Kernel Lean 4 Axiom Trace (`Rhombitrihexagonal11_30.lean`)

- **Compiler:** Lean `4.34.0` (`arm64-apple-darwin24.6.0`), `Init`-only (zero Mathlib).
- **Build:** `8.09 s`, `0` errors, `0` warnings, `0` `sorry`, `0` `admit`, `0` `native_decide`, `0` custom axioms.
- **Scale:** `1,584` lines, `44` public theorems (`117` total including private helpers).
- **Transitive `#print axioms` check (all `44` public theorems):** strictly subset of `{propext, Classical.choice, Quot.sound}`.
  - `countValidB2_eq`: zero axioms.
  - `all_valid_ge_22`: `[propext]`.
  - `periodicCode_strip30_count`: `[propext, Quot.sound]`.
  - `periodicCode_isIdentifyingCode`, `every_vertex_charge_ge_22`, `finite_region_density_bound`, `boxN_density_lower_bound`: `[propext, Classical.choice, Quot.sound]`.
- **Bridge completeness:** `identifyingCode_validB2` and `globalCharge60_eq_local` derive the `13`-bit local constraints and edge potentials directly from `IsIdentifyingCode C` and `nbrs3464` inside Lean.

## 3. Minor Tightenings and Honest Disclosures

1. **Snub-square LCM denominator:** `snub_square_3^2.4.3.4_QQ_EXACT_7_22.json` has `674` nonzero rules with a `25`-digit LCM denominator (`2367592596575466786738872`). Exact `fractions.Fraction` arithmetic handles this without rounding loss. Reducing the denominator is a cosmetic improvement only.
2. **Truncated trihexagonal `4.6.12` conservation and `int64_t` safety:**
   - Every 4-cycle `Q_m` lies between exactly two 12-gons; reversing orientation swaps `(A, B)` and `(B, A)`, so `phi_Q` cancels identically.
   - Every 6-gon `H_m` lies between exactly three 12-gons; `(2 - 1 - 1) = 0` cancels identically for each edge orbit.
   - Maximum scaled transition weight satisfies `|w| <= 32,394`, so every 6-step sum obeys `|S| <= 194,364 << 2^61` (zero `int64_t` overflow risk).
   - `verify_all_archimedean_standalone.py` checks `Q = 89,424`, exact `Fraction` sums `0` on three random colorings, and zero-float `int64_t` 6-step cyclic DP (`min = 38,448 / 89,424 = 89/207`, `233` tight start states, `2.582 s`).
3. **Concurrent 2026 prior art:** See `README.md` Section 2 for TimurAutomation/Bakhodirkhodzhaev (GitHub) and Tsujimura (preprint). An automated search annotation also mentioned Zenodo record `24652309`. Live web search could not confirm that record, so do not cite it without direct inspection.

## 4. Verified Execution Receipts (27 Dec 2026)

- `python3 -I -O verify_all_archimedean_standalone.py`: exit `0`, `63.51 s`, `0` errors.
- `lean Rhombitrihexagonal11_30.lean` (Lean `4.34.0`): exit `0`, `8.09 s`, `0` errors, `0` warnings, `0` `sorry`, `0` `native_decide`.

## 5. Artifact Inventory (SHA-256)

See `MANIFEST.sha256` for the exact cryptographic digest of every file in this bundle.
