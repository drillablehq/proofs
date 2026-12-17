# Adversarial Review & Scope Audit Summary (`DRILL-001`)

Before publication, `DRILL-001` underwent independent multi-angle adversarial review covering formal specification soundness, prior-art attribution, baseline dominance, and plain-language accuracy.

## Checks Completed & Issues Resolved Prior to Release
1. **Universal Mechanism Bridge (`FullMechanism`):** Upgraded the initial core-profile proof to define a single shared `FullMechanism (V D : Nat)` type over arbitrary finite single-minded bid lists (`List (BidderId × Bundle × Nat)`) with scaled integer payments (`Int`), closing any gap between abstract proxy profiles and arbitrary deterministic mechanisms.
2. **Permutation-Closed False-Name-Proofness (`IsFNPPerm`):** Strengthened tightness on `ceil(ab/2)`-ARP from append-only fake splits to arbitrary-interleaving / permutation-closed `1 -> s` splits, while keeping the impossibility theorem (`full_impossibility_forall_mech`) under the weaker append-only hypothesis (strictly strengthening the impossibility result).
3. **Non-Vacuous Axioms & Distinct-ID Witness:** Verified `IsNPT` uses signed `Int` payments (non-vacuous `>= 0` predicate) and added an explicit kernel-checked non-vacuity witness with strictly distinct `BidderId`s and interleaved fake insertion.
4. **Honest Prior-Art & Mechanism Attribution:** Exhaustive exact-rational testing (`V = 3..16`, `100,002` `n <= 5` multi-identity profiles) revealed that our tight threshold rule is algebraically identical on `{1..V}` to `V`-independent integer-rounded Iwasaki et al. (AAMAS 2010) ARP (`ceil(ab/2)`-ARP; proved in Lean as `ceil_half_eq_pinch_thresh`). Consequently, we do not claim a new mechanism; the sole novel headline theorem is the zero-anonymity exact finite-grid deterministic ceiling `(2k+1)/(3k+1)`.

## Explicit Scope Boundaries
- Holds for `m = 2` goods (`{A, B, AB}`), deterministic allocations, single-minded valuations in `{1..V}` (`V >= 3`), and quasi-linear utility with scaled integer non-negative payments (`pay / D`).
- The discrete surplus `1 / (3 * (3k + 1))` over `2/3` is `O(1/V)` and vanishes in the continuous limit.
- `validProfile V` checks value bounds `{1..V}` without a global duplicate-ID ban; the four coupled impossibility witness profiles use strictly distinct `BidderId`s (`0, 1, 10, 20`).
