# Gem 001 — Exact Finite-Grid Efficiency Limit for Deterministic Fake-Account-Proof Auctions

- **ID:** `PRF-001` *(formerly `DRILL-001`)* | **Domain:** Algorithmic Mechanism Design (`m = 2` goods, deterministic, discrete valuations `{1..V}`)
- **Lean 4 Proof:** [fnp_staircase.lean](fnp_staircase.lean) (`Lean 4.34.0`, `Init`-only, `85` theorems, `0 sorry`, `0 warnings`, `0 native_decide`, standard axioms `[propext, Classical.choice, Quot.sound]`)
- **Independent Exact Verifier:** [verify.py](verify.py) (pure `fractions.Fraction`, exhaustive 2-bidder grids + `100,002` `n <= 5` multi-identity split profiles across `V = 3..16`, `0` violations)
- **Adversarial Audit Summary:** [AUDIT.md](AUDIT.md)

---

## Layer 0 — Plain English (ASD-STE100)

### 1. The Problem
An online platform sells two related items (`A` and `B`). Buyers bid on `A`, on `B`, or on the pair `AB`. Each buyer submits an integer bid from `1` to `V` (for example, `1` to `10` bid ticks) and pays money (`>= 0`) when they win.

On open networks, one buyer can create fake accounts ("Sybil" or false-name bids). Standard VCG auctions fail under fake accounts: one buyer can split into two accounts and win both items for less money. A **False-Name-Proof (FNP)** auction stops fake-account cheating completely, but stopping fake accounts forces the auction to lose some total value (efficiency) in the worst case.

### 2. What We Proved (One Headline Novel Theorem)
For continuous bids, Iwasaki et al. (AAMAS 2010) proved the deterministic FNP efficiency ceiling is **`2/3` (`66.7%`)**.

We prove the **exact finite-grid deterministic ceiling** for every discrete integer bid grid `{1, ..., V}` (`V >= 3`), with **zero anonymity or bidder-symmetry assumptions**:

$$r^*(V) = \frac{2k + 1}{3k + 1}, \qquad k = \left\lfloor \frac{V - 1}{2} \right\rfloor.$$

| Grid Size `V` | `k` | Exact Ceiling `r*(V)` | Decimal | Surplus Over `2/3` (`1 / (3(3k+1))`) |
| :---: | :---: | :---: | :---: | :---: |
| `V = 3, 4` | `1` | `3/4` | `75.00%` | `+1/12` (`+8.33 pp`) |
| `V = 5, 6` | `2` | `5/7` | `71.43%` | `+1/21` (`+4.76 pp`) |
| `V = 7, 8` | `3` | `7/10` | `70.00%` | `+1/30` (`+3.33 pp`) |
| `V -> inf` | `-> inf` | `2/3` | `66.67%` | `0` (recovers Iwasaki et al. 2010) |

We also prove in Lean 4 that the parameter-free integer-rounded Iwasaki Adaptive Reserve Price rule (**`ceil(ab / 2)`-ARP**) satisfies full **arbitrary-interleaving / permutation-closed FNP (`IsFNPPerm`)** and matches this staircase ceiling **exactly** for every `V >= 3` and every number of bidders `n >= 1`.

### 3. Real-World Applications
- **Tick-quantized ad auctions and cloud compute markets:** Bidding systems use discrete price ticks (`1..V`), not continuous real numbers. This theorem gives the exact worst-case efficiency guarantee for deterministic Sybil-resistant auctions at any tick granularity.
- **Permissionless token / bandwidth / spectrum allocation:** When identity checks are weak and deterministic rules are required, `ceil(ab / 2)`-ARP beats bundled VCG (`50%`) by at least `+16.7 pp` everywhere while keeping fake-account gain at zero.

---

## Layer 1 — Prior Art Split & Exact Scope Caveats

### What Is Prior Art (Credited) vs. What Is New
- **Credited Prior Art:**
  - **Iwasaki, Conitzer, Omori, Sakurai, Todo, Guo, & Yokoo (AAMAS 2010, Theorem 1 & Section 5):** Proved the continuous 2-item deterministic FNP bound `2/3` (`2/(m+1)`) and introduced the Adaptive Reserve Price (ARP) mechanism.
  - **Yokoo, Sakurai, & Matsubara (GEB 2004):** Foundational formulation of false-name-proof combinatorial auctions.
  - **Tightness Mechanism:** Exact-rational auditing (`verify.py`) confirmed that `mechPinchFull` is algebraically identical on `{1..V}` to `V`-independent integer-rounded Iwasaki ARP (`ceil(ab/2)`-ARP; proved in Lean as `ceil_half_eq_pinch_thresh`). We do **not** claim a new mechanism; we claim the exact finite-grid impossibility theorem and formal tightness proof.
- **Genuinely New Contribution:**
  - Exact zero-anonymity finite-grid deterministic impossibility theorem `full_impossibility_forall_mech` over `{1..V}` (`V >= 3`), plus machine-checked permutation-closed `IsFNPPerm` tightness (`85` zero-sorry Init-only Lean 4 theorems).

### Exact Scope & Limitations (Zero Overclaim)
1. **Two items, single-minded buyers, monetary payments:** Holds for `m = 2` goods (`{A, B, AB}`), single-minded valuations in `{1..V}`, and quasi-linear utility with non-negative monetary payments (`IsNPT` uses `Int` payments, so `p >= 0` is non-vacuous). Does **not** claim `m >= 3` or payment-free auctions.
2. **Global rational payment grid `1/D` & `validProfile`:** The Lean `FullMechanism V D` type scales payments by a common denominator `D >= 1`, and `validProfile V` checks value bounds `{1..V}` without forbidding duplicate `BidderId`s globally (while the 4 coupled impossibility witness profiles use strictly distinct `BidderId`s `0, 1, 10, 20`).
3. **Vanishing discrete surplus:** The surplus over `2/3` is exactly `1 / (3 * (3k + 1))` (`O(1/V)`), which shrinks to `0` as the bid grid refines or when randomization is allowed (see [Gem 002](../002_fnp_randomized_12_13/README.md) for the randomized `12/13` result).

---

## Layer 2 & Layer 3 — Reproduce From Scratch

```bash
# 1. Verify all 85 Lean 4.34.0 theorems (0 sorry, 0 warnings, standard axioms only)
lean fnp_staircase.lean

# 2. Verify exact Fraction hostile baseline audit (V = 3..16, 100,002 n<=5 splits)
python3 verify.py
```
