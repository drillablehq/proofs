# Adversarial Review & Scope Audit Summary (`DRILL-002`)

Before publication, `DRILL-002` underwent independent multi-angle adversarial review covering formal specification soundness, prior-art novelty, finite-`N` vs. asymptotic accuracy, and exact rational verification.

## Checks Completed & Issues Resolved Prior to Release
1. **Arbitrary-Arity `1 -> k` False-Name-Proofness (`d26FullMech_isFNP_allK`):** Upgraded the initial 2-identity FNP check to prove arbitrary-arity `1 -> k` false-name-proofness for EVERY `k >= 1` on the 64-state `D = 26` mechanism via exact 8-corner 3-channel convex-hull evaluation over `{0, 1}^3` (backed by `2,139,696` exhaustive `k = 1..5` + `20,000` random `n <= 12, k <= 8` pure-`Fraction` checks with `0` violations).
2. **Finite-`N` Ceilings vs. Asymptotic Limit:** Explicitly separated the finite-population ceilings `U(N) = (10 + 24 * 2^(N - 3)) / (9 + 26 * 2^(N - 3)) > 12/13` (`U(3) = 34/35`, `U(4) = 58/61`) from the exact asymptotic limit `lim_{N -> inf} U(N) = 12/13`, matched uniformly for all `n >= 2` by the `D = 26` lottery.
3. **Companion Real-Valued Upper Bound (`farkas_ub_real_R`):** In addition to the primary shared rational-denominator `RandMech` / `FullMechanism` pinch, added a companion theorem lifting the universal Farkas upper bound to nonnegative real-approximation sequences (`RealR := Nat -> Nat`).
4. **Literature & Payment-Model Attribution:** Screened `748` unique OpenAlex and arXiv works with `0` prior statements of this randomized FNP ratio or mechanism, while explicitly crediting Iwasaki et al. (AAMAS 2010), Hartline & Roughgarden (STOC 2008), Fotakis et al. (2013), and Yokoo et al. (GEB 2004), and clearly stating that `NPT` monetary payments (`0 <= p_i <= v_i * x_i`) are load-bearing (not payment-free).

## Explicit Scope Boundaries
- Strictly scoped to `m = 2` indivisible goods (`{A, B, AB}`), `n >= 2` bidders (`validBidList`), single-minded valuations on the discrete grid `{1, 2, 3}`, and randomized allocations with `NPT` payments.
- Does not claim `m >= 3` universality or simple template universality for `V >= 6`.
- `verify.py` independently evaluates the exact `fractions.Fraction` mechanism rules on the frozen 64-state `D = 26` tables (`mechanism_64state.json`).
