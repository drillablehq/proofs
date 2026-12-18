# Gem 002 — Exact Asymptotic `12/13` Efficiency Limit for Randomized Fake-Account-Proof Auctions (`m = 2, V = {1, 2, 3}`)

- **ID:** `PRF-002` *(formerly `DRILL-002`)* | **Domain:** Algorithmic Mechanism Design (`m = 2` goods, randomized, discrete valuations `{1, 2, 3}`)
- **Lean 4 Proof:** [randomized_fnp_12_13.lean](randomized_fnp_12_13.lean) (`Lean 4.34.0`, `Init`-only, `92` theorems, `0 sorry`, `0 warnings`, `0 native_decide`, standard axioms `[propext, Classical.choice, Quot.sound]`)
- **Independent Exact Verifier:** [verify.py](verify.py) (pure `fractions.Fraction`, **`2,139,696` exhaustive `k = 1..5` Sybil splits** + `20,000` random `n <= 12, k <= 8` splits, `0` violations, exact `min_eff = 12/13`)
- **Adversarial Audit Summary:** [AUDIT.md](AUDIT.md)

---

## Layer 0 — Plain English (ASD-STE100)

### 1. The Problem
Take the same two-item fake-account-proof auction from [Gem 001](../001_fnp_staircase/README.md) (`A`, `B`, or `AB`; valuations on the 3-level grid `{1, 2, 3}`; non-negative monetary payments `0 <= p_i <= v_i * x_i`).

If the auction must be **deterministic**, Gem 001 proves worst-case efficiency cannot beat **`3/4` (`75.00%`)**. What happens if the auction can use **randomization (lotteries)** to keep fake-account cheaters off balance?

### 2. What We Proved
We pinch the exact asymptotic randomized efficiency limit from **both sides** in pure `Init`-only Lean 4 (`92` zero-sorry theorems):

$$\lim_{N \to \infty} r^*_{\text{rand}}(m = 2, V = 3, N) = \frac{12}{13} \approx 92.31\%.$$

- **Upper Bound (Closed-Form Geometric Farkas Staircase — `ub_half`, `ub_limit`, and companion `farkas_ub_real_R`):** For every population cap `N >= 3`, no symmetric DSIC + IR + NPT + FNP randomized auction beats:

$$U(N) = \frac{10 + 24 \cdot 2^{N - 3}}{9 + 26 \cdot 2^{N - 3}}.$$

  At small `N`, `U(N)` is strictly above `12/13` (`U(3) = 34/35 = 97.14%`, `U(4) = 58/61 = 95.08%`), and as `N -> infinity`, `U(N)` converges monotonically to **`12/13`**.
- **Matching Lower Bound (Explicit 64-State `D = 26` Lottery — `d26FullMech_isFNP_allK` & `d26_mech_universal_sound_allK`):** We construct a concrete 64-state randomized auction with denominator `26` (`mechanism_64state.json`) that satisfies **arbitrary-arity `1 -> k` False-Name-Proofness for EVERY `k >= 1`** (proved via exact 8-corner 3-channel convex-hull evaluation over `{0, 1}^3`) and guarantees expected efficiency **`>= 12/13` (`92.31%`)** on every profile of size **`n >= 2`**.

| Mechanism (`m = 2, V = {1, 2, 3}`) | Fake-Account-Proof? | Worst-Case Efficiency |
| :--- | :---: | :---: |
| Uniform Random Bundle Baseline | Yes | `1/2` (`50.00%`) |
| Payment-Free Symmetric DSIC Cap | Yes (no money) | `2/3` (`66.67%`) |
| Deterministic FNP Optimum (Gem 001) | Yes (`NPT` payments) | `3/4` (`75.00%`) |
| **Our 64-State `D = 26` Randomized FNP Auction** | **Yes (all `1 -> k` splits, `NPT`)** | **`12/13` (`92.31%`, exact asymptotic optimum)** |
| Finite-`N` Optimal LP Ceilings (`N = 3`, `N = 4`) | Yes (`NPT` payments) | `34/35` (`97.14%`), `58/61` (`95.08%`) |

### 3. Real-World Applications
- **Randomization cuts Sybil welfare loss by more than two-thirds:** On the 3-tier bidding grid, deterministic FNP loses `25.0%` of total social welfare (`3/4`); our randomized lottery cuts worst-case loss down to just **`7.69%` (`12/13`)** for any number of bidders `n >= 2`, with an explicit `64`-entry lookup table that runs in microseconds.

---

## Layer 1 — Prior Art Split & Exact Scope Caveats

### What Is Prior Art (Credited) vs. What Is New
- **Credited Prior Art:**
  - **Iwasaki et al. (AAMAS 2010):** Deterministic 2-item FNP ceiling `2/3` and continuous ARP mechanism.
  - **Hartline & Roughgarden (STOC 2008):** Money-burning / non-positive-transfer (`NPT`) welfare-loss framework.
  - **Fotakis, Krysta, & Telelis (2013, arXiv:1310.0177) / Yokoo, Sakurai, & Matsubara (GEB 2004):** False-name-proof combinatorial auction foundations.
  - **Prior-Art Audit:** A multi-hop OpenAlex and arXiv audit screened `748` unique works with `0` prior statements of this randomized FNP ratio or mechanism.
- **Genuinely New Contributions:**
  1. The closed-form geometric Farkas upper bound `U(N) = (10 + 24*2^(N-3)) / (9 + 26*2^(N-3)) -> 12/13`.
  2. The explicit 64-state `D = 26` randomized FNP auction proved universal for all `n >= 2` and all `1 -> k` (`k >= 1`) Sybil splits.

### Exact Scope & Limitations (Zero Overclaim)
1. **Explicitly uses NPT monetary payments (NOT payment-free):** Every bidder pays `0 <= p_i <= v_i * x_i` (standard quasi-linear money-burning/auction utility). Payment-free symmetric DSIC is capped at `2/3 < 12/13`.
2. **Exact domain scope (`n >= 2`, `m = 2`, `V = {1, 2, 3}`):** `validBidList` requires `n >= 2` bidders with single-minded bids strictly on the discrete grid `{A, B, AB} x {1, 2, 3}`. Does **not** claim `m >= 3` universality (deterministic `m = 3, V = 3, N = 5` drops to `<= 3/4`) or general `V >= 6` template universality (`m = 2, V = 6, N = 3` undercuts the simple template at `1607/1727`).
3. **Finite-`N` vs. Asymptotic Limit:** At every finite `N >= 3`, `U(N) > 12/13`; `12/13` is the exact asymptotic limit `inf_{N >= 3} U(N)`, matched uniformly for all `n >= 2` by the `D = 26` mechanism.
4. **Rational-`D` Main Theorem + Companion Real-Valued Theorem:** The primary shared `RandMech` / `FullMechanism` upper bound quantifies over rational-denominator lotteries (`M.D >= 1`); `farkas_ub_real_R` provides a companion upper-bound proof over nonnegative real-approximation sequences (`RealR := Nat -> Nat`).
5. **Verifier Scope:** `verify.py` independently implements the exact `fractions.Fraction` mechanism semantics on the frozen 64-state `D = 26` tables (`mechanism_64state.json`) and verifies `2,139,696` exhaustive `k = 1..5` splits + `20,000` random `n <= 12, k <= 8` splits with `0` violations.

---

## Layer 2 & Layer 3 — Reproduce From Scratch

```bash
# 1. Verify all 92 Lean 4.34.0 theorems (0 sorry, 0 warnings, standard axioms only)
lean randomized_fnp_12_13.lean

# 2. Verify 2,139,696 exhaustive k=1..5 + 20,000 random n<=12 k<=8 splits in pure Fraction
python3 verify.py
```
