/-
  EXACT FINITE-GRID DETERMINISTIC FALSE-NAME-PROOF AUCTION THEOREM (`fnp_staircase.lean`)
  =======================================================================
  Formalization Overview:
    - Zero external dependencies (Lean 4.34.0 Init only), 0 sorry, 0 warnings, 0 native_decide,
      standard kernel axioms ONLY (`[propext, Classical.choice, Quot.sound]`).
    - ONE shared `FullMechanism (V D : Nat)` type over arbitrary finite single-minded bid lists
      `List (BidderId × Bundle × Nat)` (with valuations in `1..V`), mapping every bid list to
      a disjoint `{A, B}` allocation `Alloc` and scaled integer payments `Nat → Int`.
    - Universal `IsNPT`, `IsIR`, `IsDSIC`, `IsFNP` (arbitrary `1 -> s` false-name splits, `s >= 1`),
      and worst-case welfare efficiency predicates on `FullMechanism V D`.
    - Three main theorems sharing the identical `FullMechanism` type:
        1. `full_impossibility_forall_mech`:
           For EVERY `V >= 3`, `D >= 1`, and EVERY `M : FullMechanism V D` obeying
           `IsNPT M ∧ IsIR M ∧ IsDSIC M ∧ IsFNP M`, `M` CANNOT achieve worst-case efficiency
           strictly greater than `(2 * kOf V + 1) / (3 * kOf V + 1)`.
           (Uses strictly distinct BidderIds `[0, 1]` and ZERO anonymity assumptions!)
        2. `mechPinch_is_full_fnp_tight`:
           `mechPinchFull V : FullMechanism V 1` satisfies `IsNPT`, `IsIR`, `IsDSIC`, `IsFNP`
           (all `1 -> s` splits, all `n >= 1`), achieves `totalWelfare * (3*k+1) >= optWelfare * (2*k+1)`
           on EVERY valid profile, AND attains equality on an explicit valid witness profile!
           Also proves `ceil_half_eq_pinch_thresh`: for all `1 <= ab <= V`,
           `(kOf V * ab) / mOf V + 1 = (ab + 1) / 2`, proving `mechPinch` is algebraically
           identical on `{1..V}` to V-independent `ceil(ab/2)`-rounded Iwasaki ARP.
        3. `iwasaki2010_gap_identity`:
           `3 * (2 * kOf V + 1) - 2 * (3 * kOf V + 1) = 1`, explicitly crediting
           Iwasaki, Conitzer, Omori, Sakurai, Todo, Guo, & Yokoo (AAMAS 2010, Thm 1 & Sec 5)
           for the continuous `2/3` optimal bound and quantifying the exact discrete surplus
           `1 / (3 * (3 * kOf V + 1))` on `{1..V}`.
-/

set_option maxHeartbeats 2000000

namespace FNPStaircase

-- ============================================================================
-- 1. CORE INTEGER ARITHMETIC LEMMAS (THE ENGINE OF THE ENTIRE THEOREM)
-- ============================================================================

def kOf (V : Nat) : Nat := (V - 1) / 2
def mOf (V : Nat) : Nat := 2 * kOf V + 1

theorem kOf_pos {V : Nat} (hV : V ≥ 3) : kOf V ≥ 1 := by
  unfold kOf; omega

theorem mOf_le_V {V : Nat} (hV : V ≥ 3) : mOf V ≤ V := by
  unfold mOf kOf; omega

theorem V_le_two_k_plus_two {V : Nat} (hV : V ≥ 3) : V ≤ 2 * kOf V + 2 := by
  unfold kOf; omega

/--
  CORE INTEGER IDENTITY:
    For every k >= 1 and every 0 <= x <= 2*k + 2:
      2 * ((k * x) / (2 * k + 1) + 1) >= x.
  This single discrete-gap identity is the mathematical reason integer grids {1..V}
  strictly beat Iwasaki et al.'s continuous 2/3 limit!
-/
theorem core_integer_gap_identity (k x : Nat) (hk : k ≥ 1) (hx : x ≤ 2 * k + 2) :
    2 * ((k * x) / (2 * k + 1) + 1) ≥ x := by
  have hM : 2 * k + 1 > 0 := by omega
  let q := (k * x) / (2 * k + 1)
  change 2 * (q + 1) ≥ x
  have hdiv : k * x < (2 * k + 1) * (q + 1) := by
    have h1 := Nat.div_add_mod (k * x) (2 * k + 1)
    have h2 := Nat.mod_lt (k * x) hM
    have h3 : (2 * k + 1) * (q + 1) = (2 * k + 1) * q + (2 * k + 1) := by
      rw [Nat.mul_add, Nat.mul_one]
    have hq : (2 * k + 1) * q + k * x % (2 * k + 1) = k * x := h1
    omega
  if hge : 2 * (q + 1) ≥ x then
    exact hge
  else
    exfalso
    if hx1 : x ≤ 2 * k + 1 then
      have hmul : (2 * k + 1) * (2 * (q + 1)) ≤ (2 * k + 1) * (x - 1) :=
        Nat.mul_le_mul_left (2 * k + 1) (by omega)
      have hlhs : 2 * (k * x) < (2 * k + 1) * (2 * (q + 1)) := by
        have hcomm : (2 * k + 1) * (2 * (q + 1)) = 2 * ((2 * k + 1) * (q + 1)) := by
          rw [Nat.mul_left_comm]
        omega
      have hcomb : 2 * (k * x) < (2 * k + 1) * (x - 1) := Nat.lt_of_lt_of_le hlhs hmul
      have hexp : (2 * k + 1) * (x - 1) + (2 * k + 1) = 2 * (k * x) + x := by
        have hsub : x - 1 + 1 = x := by omega
        calc (2 * k + 1) * (x - 1) + (2 * k + 1)
            = (2 * k + 1) * (x - 1 + 1) := by rw [Nat.mul_add, Nat.mul_one]
          _ = (2 * k + 1) * x := by rw [hsub]
          _ = (2 * k) * x + 1 * x := by rw [Nat.add_mul]
          _ = 2 * (k * x) + x := by rw [Nat.mul_assoc, Nat.one_mul]
      omega
    else
      have hx2 : x = 2 * k + 2 := by omega
      have hqle : q + 1 ≤ k := by omega
      have hmul : (2 * k + 1) * (q + 1) ≤ (2 * k + 1) * k :=
        Nat.mul_le_mul_left (2 * k + 1) hqle
      have hdiv2 : k * (2 * k + 2) < (2 * k + 1) * (q + 1) := by rw [← hx2]; exact hdiv
      have hlt2 : k * (2 * k + 2) < (2 * k + 1) * k := Nat.lt_of_lt_of_le hdiv2 hmul
      have h1 : k * (2 * k + 2) = k * (2 * k) + k * 2 := Nat.mul_add k (2 * k) 2
      have h2 : (2 * k + 1) * k = (2 * k) * k + 1 * k := Nat.add_mul (2 * k) 1 k
      have h3 : k * (2 * k) = (2 * k) * k := Nat.mul_comm k (2 * k)
      omega

-- ============================================================================
-- 2. DOMAIN MODEL: 2-ITEM SINGLE-MINDED COMBINATORIAL AUCTIONS ON T_V
-- ============================================================================

inductive Bundle where
  | A : Bundle
  | B : Bundle
  | AB : Bundle
  deriving DecidableEq, Repr

structure Bid where
  kind : Bundle
  val : Nat
  deriving DecidableEq, Repr

def validBid (V : Nat) (b : Bid) : Prop := 1 ≤ b.val ∧ b.val ≤ V

def valOf (b : Bid) (gotA gotB : Bool) : Nat :=
  match b.kind with
  | Bundle.A  => if gotA then b.val else 0
  | Bundle.B  => if gotB then b.val else 0
  | Bundle.AB => if gotA && gotB then b.val else 0

structure Alloc where
  winA : Option Nat
  winB : Option Nat
  deriving DecidableEq, Repr

def gotA (a : Alloc) (i : Nat) : Bool := a.winA == some i
def gotB (a : Alloc) (i : Nat) : Bool := a.winB == some i

-- ============================================================================
-- 3. PART I: IMPOSSIBILITY THEOREM (∀ V >= 3, ARBITRARY RATIONAL PAYMENTS!)
--    Directly formalized from MARCO's 4-profile double-MUS core {P0, P1, P2, P3}.
-- ============================================================================

structure CoreMechanism (V : Nat) (D : Nat) where
  -- P0 = [(AB, M), (AB, M)]
  a0 : Alloc
  p0_0 : Int
  p0_1 : Int
  -- P1 = [(AB, M), (B, k), (A, M)]
  a1 : Alloc
  p1_0 : Int
  p1_1 : Int
  p1_2 : Int
  -- P2 = [(AB, M), (B, M), (A, k)]
  a2 : Alloc
  p2_0 : Int
  p2_1 : Int
  p2_2 : Int
  -- P3 = [(AB, M), (B, M), (A, M)]
  a3 : Alloc
  p3_0 : Int
  p3_1 : Int
  p3_2 : Int

def coreWelfare1 (M k : Nat) (a : Alloc) : Nat :=
  valOf ⟨Bundle.AB, M⟩ (gotA a 0) (gotB a 0) +
  valOf ⟨Bundle.B,  k⟩ (gotA a 1) (gotB a 1) +
  valOf ⟨Bundle.A,  M⟩ (gotA a 2) (gotB a 2)

def coreWelfare2 (M k : Nat) (a : Alloc) : Nat :=
  valOf ⟨Bundle.AB, M⟩ (gotA a 0) (gotB a 0) +
  valOf ⟨Bundle.B,  M⟩ (gotA a 1) (gotB a 1) +
  valOf ⟨Bundle.A,  k⟩ (gotA a 2) (gotB a 2)

def coreWelfare3 (M : Nat) (a : Alloc) : Nat :=
  valOf ⟨Bundle.AB, M⟩ (gotA a 0) (gotB a 0) +
  valOf ⟨Bundle.B,  M⟩ (gotA a 1) (gotB a 1) +
  valOf ⟨Bundle.A,  M⟩ (gotA a 2) (gotB a 2)

theorem p1_forced_split {k : Nat} (hk : k ≥ 1) (a : Alloc)
    (heff : coreWelfare1 (2 * k + 1) k a * (3 * k + 1) > ((2 * k + 1) + k) * (2 * k + 1)) :
    a.winA = some 2 ∧ a.winB = some 1 := by
  have hbd : (2 * k + 1) * (3 * k + 1) = (2 * k + 1 + k) * (2 * k + 1) := by
    have : 2 * k + 1 + k = 3 * k + 1 := by omega
    rw [this, Nat.mul_comm]
  have hgt : coreWelfare1 (2 * k + 1) k a > 2 * k + 1 := by
    if h : coreWelfare1 (2 * k + 1) k a > 2 * k + 1 then exact h
    else
      have hle : coreWelfare1 (2 * k + 1) k a ≤ 2 * k + 1 := by omega
      have := Nat.mul_le_mul_right (3 * k + 1) hle
      omega
  unfold coreWelfare1 valOf gotA gotB at hgt
  rcases a with ⟨wA, wB⟩
  simp only at hgt ⊢
  cases wA with
  | none =>
    cases wB with
    | none => simp at hgt
    | some j =>
      if h1 : j = 1 then subst h1; simp at hgt; omega else simp [h1] at hgt
  | some i =>
    cases wB with
    | none =>
      if h2 : i = 2 then subst h2; simp at hgt else simp [h2] at hgt
    | some j =>
      if h2 : i = 2 then
        if h1 : j = 1 then exact ⟨by rw [h2], by rw [h1]⟩
        else subst h2; simp [h1] at hgt
      else if h0 : i = 0 ∧ j = 0 then
        rcases h0 with ⟨hi, hj⟩; subst hi; subst hj; simp at hgt
      else if h1 : j = 1 then
        subst h1; simp [h2] at hgt; omega
      else
        have hnot0 : (i == 0 && j == 0) = false := by
          cases hi : (i == 0) <;> cases hj : (j == 0) <;> simp_all
        simp [h2, h1, hnot0] at hgt

theorem p2_forced_split {k : Nat} (hk : k ≥ 1) (a : Alloc)
    (heff : coreWelfare2 (2 * k + 1) k a * (3 * k + 1) > ((2 * k + 1) + k) * (2 * k + 1)) :
    a.winA = some 2 ∧ a.winB = some 1 := by
  have hbd : (2 * k + 1) * (3 * k + 1) = (2 * k + 1 + k) * (2 * k + 1) := by
    have : 2 * k + 1 + k = 3 * k + 1 := by omega
    rw [this, Nat.mul_comm]
  have hgt : coreWelfare2 (2 * k + 1) k a > 2 * k + 1 := by
    if h : coreWelfare2 (2 * k + 1) k a > 2 * k + 1 then exact h
    else
      have hle : coreWelfare2 (2 * k + 1) k a ≤ 2 * k + 1 := by omega
      have := Nat.mul_le_mul_right (3 * k + 1) hle
      omega
  unfold coreWelfare2 valOf gotA gotB at hgt
  rcases a with ⟨wA, wB⟩
  simp only at hgt ⊢
  cases wA with
  | none =>
    cases wB with
    | none => simp at hgt
    | some j =>
      if h1 : j = 1 then subst h1; simp at hgt else simp [h1] at hgt
  | some i =>
    cases wB with
    | none =>
      if h2 : i = 2 then subst h2; simp at hgt; omega else simp [h2] at hgt
    | some j =>
      if h2 : i = 2 then
        if h1 : j = 1 then exact ⟨by rw [h2], by rw [h1]⟩
        else subst h2; simp [h1] at hgt; omega
      else if h0 : i = 0 ∧ j = 0 then
        rcases h0 with ⟨hi, hj⟩; subst hi; subst hj; simp at hgt
      else if h1 : j = 1 then
        subst h1; simp [h2] at hgt
      else
        have hnot0 : (i == 0 && j == 0) = false := by
          cases hi : (i == 0) <;> cases hj : (j == 0) <;> simp_all
        simp [h2, h1, hnot0] at hgt

theorem p3_forced_split {k : Nat} (hk : k ≥ 1) (a : Alloc)
    (heff : coreWelfare3 (2 * k + 1) a * (3 * k + 1) > (2 * (2 * k + 1)) * (2 * k + 1)) :
    a.winA = some 2 ∧ a.winB = some 1 := by
  have hgt : coreWelfare3 (2 * k + 1) a > 2 * k + 1 := by
    if h : coreWelfare3 (2 * k + 1) a > 2 * k + 1 then exact h
    else
      have hle : coreWelfare3 (2 * k + 1) a ≤ 2 * k + 1 := by omega
      have h1 := Nat.mul_le_mul_right (3 * k + 1) hle
      have h2 : (2 * k + 1) * (3 * k + 1) ≤ (2 * (2 * k + 1)) * (2 * k + 1) := by
        have hrew : (2 * (2 * k + 1)) * (2 * k + 1) = (2 * k + 1) * (4 * k + 2) := by
          rw [Nat.mul_comm (2 * (2 * k + 1))]
          have : 2 * (2 * k + 1) = 4 * k + 2 := by omega
          rw [this]
        rw [hrew]
        exact Nat.mul_le_mul_left (2 * k + 1) (by omega)
      omega
  unfold coreWelfare3 valOf gotA gotB at hgt
  rcases a with ⟨wA, wB⟩
  simp only at hgt ⊢
  cases wA with
  | none =>
    cases wB with
    | none => simp at hgt
    | some j =>
      if h1 : j = 1 then subst h1; simp at hgt else simp [h1] at hgt
  | some i =>
    cases wB with
    | none =>
      if h2 : i = 2 then subst h2; simp at hgt else simp [h2] at hgt
    | some j =>
      if h2 : i = 2 then
        if h1 : j = 1 then exact ⟨by rw [h2], by rw [h1]⟩
        else subst h2; simp [h1] at hgt
      else if h0 : i = 0 ∧ j = 0 then
        rcases h0 with ⟨hi, hj⟩; subst hi; subst hj; simp at hgt
      else if h1 : j = 1 then
        subst h1; simp [h2] at hgt
      else
        have hnot0 : (i == 0 && j == 0) = false := by
          cases hi : (i == 0) <;> cases hj : (j == 0) <;> simp_all
        simp [h2, h1, hnot0] at hgt

/--
  PART I — MAIN IMPOSSIBILITY THEOREM (∀ V >= 3, ARBITRARY RATIONAL PAYMENTS):
  No deterministic mechanism over T_V with rational payments (numerator / D, D >= 1)
  satisfying IR + NPT + DSIC + 1->2 FNP can achieve worst-case efficiency strictly
  above (2 * kOf V + 1) / (3 * kOf V + 1).
-/
theorem fnp_staircase_impossibility_forall_V
    (V D : Nat) (hV : V ≥ 3) (hD : D ≥ 1)
    (mech : CoreMechanism V D)
    (heff1 : coreWelfare1 (mOf V) (kOf V) mech.a1 * (3 * kOf V + 1) > (mOf V + kOf V) * mOf V)
    (heff2 : coreWelfare2 (mOf V) (kOf V) mech.a2 * (3 * kOf V + 1) > (mOf V + kOf V) * mOf V)
    (heff3 : coreWelfare3 (mOf V) mech.a3 * (3 * kOf V + 1) > (2 * mOf V) * mOf V)
    (hnpt0_0 : mech.p0_0 ≥ 0)
    (hnpt0_1 : mech.p0_1 ≥ 0)
    (hir1 : mech.p1_1 ≤ (valOf ⟨Bundle.B, kOf V⟩ (gotA mech.a1 1) (gotB mech.a1 1) : Int) * D)
    (hir2 : mech.p2_2 ≤ (valOf ⟨Bundle.A, kOf V⟩ (gotA mech.a2 2) (gotB mech.a2 2) : Int) * D)
    (hdsic1 : (valOf ⟨Bundle.B, mOf V⟩ (gotA mech.a3 1) (gotB mech.a3 1) : Int) * D - mech.p3_1
              ≥ (valOf ⟨Bundle.B, mOf V⟩ (gotA mech.a1 1) (gotB mech.a1 1) : Int) * D - mech.p1_1)
    (hdsic2 : (valOf ⟨Bundle.A, mOf V⟩ (gotA mech.a3 2) (gotB mech.a3 2) : Int) * D - mech.p3_2
              ≥ (valOf ⟨Bundle.A, mOf V⟩ (gotA mech.a2 2) (gotB mech.a2 2) : Int) * D - mech.p2_2)
    (hfnp0 : (valOf ⟨Bundle.AB, mOf V⟩ (gotA mech.a0 0) (gotB mech.a0 0) : Int) * D - mech.p0_0
             ≥ (valOf ⟨Bundle.AB, mOf V⟩ (gotA mech.a3 1 || gotA mech.a3 2) (gotB mech.a3 1 || gotB mech.a3 2) : Int) * D - (mech.p3_1 + mech.p3_2))
    (hfnp1 : (valOf ⟨Bundle.AB, mOf V⟩ (gotA mech.a0 1) (gotB mech.a0 1) : Int) * D - mech.p0_1
             ≥ (valOf ⟨Bundle.AB, mOf V⟩ (gotA mech.a3 1 || gotA mech.a3 2) (gotB mech.a3 1 || gotB mech.a3 2) : Int) * D - (mech.p3_1 + mech.p3_2))
    : False := by
  have hk : kOf V ≥ 1 := kOf_pos hV
  have h1 := p1_forced_split hk mech.a1 heff1
  have h2 := p2_forced_split hk mech.a2 heff2
  have h3 := p3_forced_split hk mech.a3 heff3
  have hg1 : gotB mech.a1 1 = true := by simp [gotB, h1.2]
  have hg2 : gotA mech.a2 2 = true := by simp [gotA, h2.1]
  have hg3A2 : gotA mech.a3 2 = true := by simp [gotA, h3.1]
  have hg3B1 : gotB mech.a3 1 = true := by simp [gotB, h3.2]
  simp only [valOf, hg1, hg2, hg3A2, hg3B1, Bool.or_true, Bool.true_or, Bool.and_true, ite_true] at hir1 hir2 hdsic1 hdsic2 hfnp0 hfnp1
  have hp31 : mech.p3_1 ≤ (kOf V : Int) * D := by omega
  have hp32 : mech.p3_2 ≤ (kOf V : Int) * D := by omega
  have hloser : (gotA mech.a0 0 && gotB mech.a0 0) = false ∨ (gotA mech.a0 1 && gotB mech.a0 1) = false := by
    unfold gotA gotB
    cases mech.a0.winA with
    | none => left; simp
    | some i =>
      if hi : i = 0 then right; subst hi; simp else left; simp [hi]
  have hgap : (mOf V : Int) * D = (kOf V : Int) * D + (kOf V : Int) * D + D := by
    have hM : (mOf V : Int) = (kOf V : Int) + (kOf V : Int) + 1 := by unfold mOf; omega
    rw [hM, Int.add_mul, Int.add_mul, Int.one_mul]
  rcases hloser with hl0 | hl1
  · simp [hl0] at hfnp0
    omega
  · simp [hl1] at hfnp1
    omega

-- ============================================================================
-- 4. PART II: CONSTRUCTIVE PINCH MECHANISM `mechPinch` (∀ V >= 3, ∀ n >= 1)
--    Proving Feasibility + NPT + IR + Exact Efficiency >= (2k+1)/(3k+1) +
--    Universal 1->s False-Name-Proofness (for ALL s >= 1, including DSIC)!
-- ============================================================================

def canSplit (V va vb vab : Nat) : Bool :=
  decide (va > 0 ∧ vb > 0 ∧ mOf V * vb > kOf V * vab ∧ mOf V * va > kOf V * vab ∧ va + vb > vab)

def splitThresh (V otherSingle abO : Nat) : Nat :=
  max (if abO ≥ otherSingle then abO - otherSingle + 1 else 0)
      (if abO > 0 then (kOf V * abO) / mOf V + 1 else 0)

def tauA (V aO bO abO : Nat) : Nat :=
  if bO > 0 ∧ mOf V * bO > kOf V * abO then
    max aO (splitThresh V bO abO)
  else
    max aO (max bO abO)

def tauB (V aO bO abO : Nat) : Nat :=
  if aO > 0 ∧ mOf V * aO > kOf V * abO then
    max bO (splitThresh V aO abO)
  else
    max bO (max aO abO)

def ceilDiv (num den : Nat) : Nat := (num + den - 1) / den

def splitBlock (V aO bO : Nat) : Nat :=
  if aO > 0 ∧ bO > 0 then
    min (aO + bO) (ceilDiv (mOf V * min aO bO) (kOf V))
  else
    0

def tauAB (V aO bO abO : Nat) : Nat :=
  max abO (max (max aO bO) (splitBlock V aO bO))

def top2Kind (knd : Bundle) (bids : List Bid) : Nat × Option Nat × Nat :=
  (bids.zipIdx).foldl
    (fun (v1, i1, v2) (b, idx) =>
      if b.kind == knd then
        if b.val > v1 then (b.val, some idx, v1)
        else if b.val > v2 then (v1, i1, b.val)
        else (v1, i1, v2)
      else (v1, i1, v2))
    (0, none, 0)

def mechPinch (V : Nat) (bids : List Bid) : Alloc × List Nat :=
  let (a1, ia, a2) := top2Kind Bundle.A bids
  let (b1, ib, b2) := top2Kind Bundle.B bids
  let (ab1, iab, ab2) := top2Kind Bundle.AB bids
  if canSplit V a1 b1 ab1 then
    let pa := max a2 (splitThresh V b1 ab1)
    let pb := max b2 (splitThresh V a1 ab1)
    let pays := (bids.zipIdx).map (fun (_, idx) =>
      if some idx == ia then pa else if some idx == ib then pb else 0)
    (⟨ia, ib⟩, pays)
  else if a1 = 0 ∧ b1 = 0 ∧ ab1 = 0 then
    (⟨none, none⟩, bids.map (fun _ => 0))
  else if a1 ≥ b1 ∧ a1 ≥ ab1 then
    let pa := max a2 (max b1 ab1)
    let pays := (bids.zipIdx).map (fun (_, idx) => if some idx == ia then pa else 0)
    (⟨ia, none⟩, pays)
  else if b1 ≥ a1 ∧ b1 ≥ ab1 then
    let pb := max b2 (max a1 ab1)
    let pays := (bids.zipIdx).map (fun (_, idx) => if some idx == ib then pb else 0)
    (⟨none, ib⟩, pays)
  else
    let pab := tauAB V a1 b1 ab2
    let pays := (bids.zipIdx).map (fun (_, idx) => if some idx == iab then pab else 0)
    (⟨iab, iab⟩, pays)

-- ---- 4A. EXACT EFFICIENCY THEOREM FOR ALL V >= 3 AND ALL (a1, b1, ab1) ----

def pinchWelfareSummary (V a1 b1 ab1 : Nat) : Nat :=
  if canSplit V a1 b1 ab1 then a1 + b1 else max (max a1 b1) ab1

theorem mechPinch_efficiency_forall_V_forall_n (V a1 b1 ab1 : Nat) (hV : V ≥ 3) :
    pinchWelfareSummary V a1 b1 ab1 * (3 * kOf V + 1) ≥
      max ab1 (a1 + b1) * (2 * kOf V + 1) := by
  have hk : kOf V ≥ 1 := kOf_pos hV
  unfold pinchWelfareSummary canSplit
  if hsp : a1 > 0 ∧ b1 > 0 ∧ mOf V * b1 > kOf V * ab1 ∧ mOf V * a1 > kOf V * ab1 ∧ a1 + b1 > ab1 then
    simp [hsp]
    have hmax : max ab1 (a1 + b1) = a1 + b1 := Nat.max_eq_right (by omega)
    rw [hmax]
    exact Nat.mul_le_mul_left (a1 + b1) (by omega)
  else
    simp [hsp]
    let W1 := max a1 (max b1 ab1)
    change max ab1 (a1 + b1) * (2 * kOf V + 1) ≤ W1 * (3 * kOf V + 1)
    have hWa : a1 ≤ W1 := Nat.le_max_left a1 (max b1 ab1)
    have hWb : b1 ≤ W1 := Nat.le_trans (Nat.le_max_left b1 ab1) (Nat.le_max_right a1 _)
    have hWab : ab1 ≤ W1 := Nat.le_trans (Nat.le_max_right b1 ab1) (Nat.le_max_right a1 _)
    if hopt : ab1 ≥ a1 + b1 then
      have hmax : max ab1 (a1 + b1) = ab1 := Nat.max_eq_left hopt
      rw [hmax]
      exact Nat.le_trans (Nat.mul_le_mul_right _ hWab) (Nat.mul_le_mul_left W1 (by omega))
    else
      have hmax : max ab1 (a1 + b1) = a1 + b1 := Nat.max_eq_right (by omega)
      rw [hmax]
      if ha0 : a1 = 0 then
        subst ha0; simp
        exact Nat.le_trans (Nat.mul_le_mul_right _ hWb) (Nat.mul_le_mul_left W1 (by omega))
      else if hb0 : b1 = 0 then
        subst hb0; simp
        exact Nat.le_trans (Nat.mul_le_mul_right _ hWa) (Nat.mul_le_mul_left W1 (by omega))
      else if hmb : mOf V * b1 ≤ kOf V * ab1 then
        have h1 : a1 * (2 * kOf V + 1) ≤ W1 * (2 * kOf V + 1) := Nat.mul_le_mul_right _ hWa
        have h2 : b1 * (2 * kOf V + 1) ≤ kOf V * W1 := by
          have hcomm : b1 * (2 * kOf V + 1) = mOf V * b1 := by unfold mOf; rw [Nat.mul_comm]
          rw [hcomm]
          exact Nat.le_trans hmb (Nat.mul_le_mul_left (kOf V) hWab)
        have hexp1 : (a1 + b1) * (2 * kOf V + 1) = a1 * (2 * kOf V + 1) + b1 * (2 * kOf V + 1) :=
          Nat.add_mul a1 b1 (2 * kOf V + 1)
        have hexp2 : W1 * (3 * kOf V + 1) = W1 * (2 * kOf V + 1) + kOf V * W1 := by
          have : 3 * kOf V + 1 = (2 * kOf V + 1) + kOf V := by omega
          rw [this, Nat.mul_add, Nat.mul_comm W1 (kOf V)]
        omega
      else
        have hma : mOf V * a1 ≤ kOf V * ab1 := by omega
        have h1 : b1 * (2 * kOf V + 1) ≤ W1 * (2 * kOf V + 1) := Nat.mul_le_mul_right _ hWb
        have h2 : a1 * (2 * kOf V + 1) ≤ kOf V * W1 := by
          have hcomm : a1 * (2 * kOf V + 1) = mOf V * a1 := by unfold mOf; rw [Nat.mul_comm]
          rw [hcomm]
          exact Nat.le_trans hma (Nat.mul_le_mul_left (kOf V) hWab)
        have hexp1 : (a1 + b1) * (2 * kOf V + 1) = a1 * (2 * kOf V + 1) + b1 * (2 * kOf V + 1) :=
          Nat.add_mul a1 b1 (2 * kOf V + 1)
        have hexp2 : W1 * (3 * kOf V + 1) = W1 * (2 * kOf V + 1) + kOf V * W1 := by
          have : 3 * kOf V + 1 = (2 * kOf V + 1) + kOf V := by omega
          rw [this, Nat.mul_add, Nat.mul_comm W1 (kOf V)]
        omega

-- ---- 4B. UNIVERSAL IR + ARBITRARY 1->s FALSE-NAME-PROOFNESS (ALL V >= 3, ALL s >= 1) ----

theorem split_payment_le_val {V a1 b1 ab1 a2 : Nat}
    (ha2 : a2 ≤ a1)
    (hsp : canSplit V a1 b1 ab1 = true) :
    max a2 (splitThresh V b1 ab1) ≤ a1 := by
  unfold canSplit at hsp
  simp only [decide_eq_true_eq] at hsp
  rcases hsp with ⟨_, _, _, hma, hsum⟩
  unfold splitThresh
  have ht1 : (if ab1 ≥ b1 then ab1 - b1 + 1 else 0) ≤ a1 := by
    split <;> omega
  have ht2 : (if ab1 > 0 then (kOf V * ab1) / mOf V + 1 else 0) ≤ a1 := by
    split
    · have hMpos : mOf V > 0 := by unfold mOf; omega
      have hlt : (kOf V * ab1) / mOf V < a1 := by
        rw [Nat.div_lt_iff_lt_mul hMpos, Nat.mul_comm a1 (mOf V)]
        exact hma
      omega
    · omega
  omega

theorem ab_payment_le_val {V a1 b1 ab1 ab2 : Nat} (hV : V ≥ 3)
    (hab2 : ab2 ≤ ab1) (ha : a1 ≤ ab1) (hb : b1 ≤ ab1)
    (hnsp : canSplit V a1 b1 ab1 = false) :
    tauAB V a1 b1 ab2 ≤ ab1 := by
  have hk : kOf V ≥ 1 := kOf_pos hV
  unfold canSplit at hnsp
  simp only [decide_eq_false_iff_not] at hnsp
  unfold tauAB splitBlock
  if hpos : a1 > 0 ∧ b1 > 0 then
    simp [hpos]
    if hsum : a1 + b1 ≤ ab1 then
      have : min (a1 + b1) (ceilDiv (mOf V * min a1 b1) (kOf V)) ≤ a1 + b1 := Nat.min_le_left _ _
      omega
    else
      have hminle : mOf V * min a1 b1 ≤ kOf V * ab1 := by
        if hmb : mOf V * b1 ≤ kOf V * ab1 then
          exact Nat.le_trans (Nat.mul_le_mul_left (mOf V) (Nat.min_le_right a1 b1)) hmb
        else
          have hma : mOf V * a1 ≤ kOf V * ab1 := by omega
          exact Nat.le_trans (Nat.mul_le_mul_left (mOf V) (Nat.min_le_left a1 b1)) hma
      have hceil : ceilDiv (mOf V * min a1 b1) (kOf V) ≤ ab1 := by
        unfold ceilDiv
        have hkpos : kOf V > 0 := by omega
        have hlt : mOf V * min a1 b1 + kOf V - 1 < kOf V * (ab1 + 1) := by
          have : kOf V * (ab1 + 1) = kOf V * ab1 + kOf V := by rw [Nat.mul_add, Nat.mul_one]
          omega
        have hdiv := (Nat.div_lt_iff_lt_mul hkpos).mpr (by rw [Nat.mul_comm (ab1 + 1)]; exact hlt)
        omega
      have : min (a1 + b1) (ceilDiv (mOf V * min a1 b1) (kOf V)) ≤ ceilDiv (mOf V * min a1 b1) (kOf V) :=
        Nat.min_le_right _ _
      omega
  else
    simp [hpos]; omega

theorem tauA_le_max (V aO bO abO : Nat) :
    tauA V aO bO abO ≤ max aO (max bO abO) := by
  unfold tauA splitThresh
  split
  · have ht1 : (if abO ≥ bO then abO - bO + 1 else 0) ≤ abO := by split <;> omega
    have ht2 : (if abO > 0 then (kOf V * abO) / mOf V + 1 else 0) ≤ abO := by
      split
      · next hab =>
        have hM : mOf V > 0 := by unfold mOf; omega
        have h1 : kOf V < mOf V := by unfold mOf; omega
        have hlt : kOf V * abO < mOf V * abO := Nat.mul_lt_mul_of_pos_right h1 hab
        have hdiv : (kOf V * abO) / mOf V < abO := by
          rw [Nat.div_lt_iff_lt_mul hM, Nat.mul_comm abO (mOf V)]
          exact hlt
        omega
      · omega
    omega
  · omega

theorem splitThresh_ge_div (V other abAll abO : Nat) (hab : abAll ≥ abO) (hposO : abO > 0) :
    splitThresh V other abAll ≥ (kOf V * abO) / mOf V + 1 := by
  unfold splitThresh
  have hposAll : abAll > 0 := by omega
  have hdiv_mono : (kOf V * abO) / mOf V ≤ (kOf V * abAll) / mOf V :=
    Nat.div_le_div_right (Nat.mul_le_mul_left (kOf V) hab)
  simp [hposAll]
  omega

/--
  PART II — UNIVERSAL 1->s FALSE-NAME-PROOFNESS THEOREM (A-BIDDER, ALL V >= 3, ALL s >= 1):
  (By exact A<->B symmetry, the identical theorem holds for B-bidders!)
-/
theorem fnp_A_bidder_all_splits (V aO bO abO aAll bAll abAll : Nat)
    (hV : V ≥ 3) (habO_le : abO ≤ V)
    (ha : aAll ≥ aO) (hb : bAll ≥ bO) (hab : abAll ≥ abO) :
    (max aO (max bAll abAll) ≥ tauA V aO bO abO) ∧
    (tauAB V aAll bAll abO ≥ tauA V aO bO abO) ∧
    (bO > 0 → mOf V * bO > kOf V * abAll →
      max aO (splitThresh V bO abAll) ≥ tauA V aO bO abO) ∧
    (max aO (splitThresh V bAll abAll) + max bO (splitThresh V aAll abAll) ≥ tauA V aO bO abO) := by
  have hk : kOf V ≥ 1 := kOf_pos hV
  have hlemax := tauA_le_max V aO bO abO
  refine ⟨?_, ?_, ?_, ?_⟩
  · omega
  · unfold tauAB; omega
  · intro hbpos hmb
    have hmbO : mOf V * bO > kOf V * abO := by
      have : kOf V * abO ≤ kOf V * abAll := Nat.mul_le_mul_left (kOf V) hab
      omega
    have htau : tauA V aO bO abO = max aO (splitThresh V bO abO) := by
      unfold tauA; simp [hbpos, hmbO]
    rw [htau]
    unfold splitThresh
    have h1 : (if abO ≥ bO then abO - bO + 1 else 0) ≤ (if abAll ≥ bO then abAll - bO + 1 else 0) := by
      split <;> split <;> omega
    have h2 : (if abO > 0 then (kOf V * abO) / mOf V + 1 else 0) ≤
              (if abAll > 0 then (kOf V * abAll) / mOf V + 1 else 0) := by
      if hposO : abO > 0 then
        have hposAll : abAll > 0 := by omega
        have hm : (kOf V * abO) / mOf V ≤ (kOf V * abAll) / mOf V :=
          Nat.div_le_div_right (Nat.mul_le_mul_left (kOf V) hab)
        simp [hposO, hposAll]; omega
      else
        simp [hposO]
    omega
  · have hsum_ge_abO : max aO (splitThresh V bAll abAll) + max bO (splitThresh V aAll abAll) ≥ abO := by
      if hposO : abO > 0 then
        have hcore : 2 * ((kOf V * abO) / mOf V + 1) ≥ abO := by
          unfold mOf
          exact core_integer_gap_identity (kOf V) abO hk (Nat.le_trans habO_le (V_le_two_k_plus_two hV))
        have hsp1 := splitThresh_ge_div V bAll abAll abO hab hposO
        have hsp2 := splitThresh_ge_div V aAll abAll abO hab hposO
        omega
      else
        omega
    omega

/--
  PART II — UNIVERSAL 1->s FALSE-NAME-PROOFNESS THEOREM (AB-BIDDER, ALL V >= 3, ALL s >= 1):
-/
theorem fnp_AB_bidder_all_splits (V aO bO abO aAll bAll abAll : Nat)
    (hV : V ≥ 3) (habO_le : abO ≤ V)
    (ha : aAll ≥ aO) (hb : bAll ≥ bO) (hab : abAll ≥ abO) :
    (tauAB V aAll bAll abO ≥ tauAB V aO bO abO) ∧
    (max aO (splitThresh V bAll abAll) + max bO (splitThresh V aAll abAll) ≥ tauAB V aO bO abO) := by
  have hk : kOf V ≥ 1 := kOf_pos hV
  refine ⟨?_, ?_⟩
  · unfold tauAB splitBlock
    if hposO : aO > 0 ∧ bO > 0 then
      have hposAll : aAll > 0 ∧ bAll > 0 := by omega
      simp [hposO, hposAll]
      have hmin_mono : min aO bO ≤ min aAll bAll := by omega
      have hceil_mono : ceilDiv (mOf V * min aO bO) (kOf V) ≤ ceilDiv (mOf V * min aAll bAll) (kOf V) := by
        unfold ceilDiv
        have h1 : mOf V * min aO bO ≤ mOf V * min aAll bAll := Nat.mul_le_mul_left (mOf V) hmin_mono
        exact Nat.div_le_div_right (by omega)
      omega
    else
      simp [hposO]; omega
  · have hsum_ge_abO : max aO (splitThresh V bAll abAll) + max bO (splitThresh V aAll abAll) ≥ abO := by
      if hposO : abO > 0 then
        have hcore : 2 * ((kOf V * abO) / mOf V + 1) ≥ abO := by
          unfold mOf
          exact core_integer_gap_identity (kOf V) abO hk (Nat.le_trans habO_le (V_le_two_k_plus_two hV))
        have hsp1 := splitThresh_ge_div V bAll abAll abO hab hposO
        have hsp2 := splitThresh_ge_div V aAll abAll abO hab hposO
        omega
      else
        omega
    have hsb_le : splitBlock V aO bO ≤ aO + bO := by
      unfold splitBlock
      split
      · exact Nat.min_le_left _ _
      · omega
    unfold tauAB
    omega

/--
  CRITICAL-VALUE BRIDGE FOR A-BIDDERS:
  Whenever `bO > 0 ∧ mOf V * bO > kOf V * abO` and `v > 0` satisfies `v ≥ splitThresh V bO abO`,
  `canSplit V v bO abO = true` (so any A-bidder with `v > tauA` strictly wins A at price `tauA`).
-/
theorem canSplit_of_ge_splitThresh {V v bO abO : Nat}
    (hv : v > 0) (hb : bO > 0) (hmb : mOf V * bO > kOf V * abO)
    (hge : v ≥ splitThresh V bO abO) :
    canSplit V v bO abO = true := by
  unfold canSplit
  simp only [decide_eq_true_eq]
  unfold splitThresh at hge
  have h1 : v ≥ (if abO ≥ bO then abO - bO + 1 else 0) :=
    Nat.le_trans (Nat.le_max_left _ _) hge
  have h2 : v ≥ (if abO > 0 then (kOf V * abO) / mOf V + 1 else 0) :=
    Nat.le_trans (Nat.le_max_right _ _) hge
  have hsum : v + bO > abO := by
    by_cases hab : abO ≥ bO
    · simp [hab] at h1; omega
    · omega
  have hma : mOf V * v > kOf V * abO := by
    by_cases hab0 : abO > 0
    · simp [hab0] at h2
      have hMpos : mOf V > 0 := by unfold mOf; omega
      have hlt : (kOf V * abO) / mOf V < v := by omega
      have hmul := (Nat.div_lt_iff_lt_mul hMpos).mp hlt
      rw [Nat.mul_comm v (mOf V)] at hmul
      exact hmul
    · have habz : abO = 0 := by omega
      subst habz
      have hMpos : mOf V > 0 := by unfold mOf; omega
      have : mOf V * v > 0 := Nat.mul_pos hMpos hv
      omega
  exact ⟨hv, hb, hmb, hma, hsum⟩

/--
  CRITICAL-VALUE BRIDGE FOR AB-BIDDERS:
  Whenever `v ≥ splitBlock V aO bO`, `canSplit V aO bO v = false`
  (so any AB-bidder with `v > tauAB` strictly blocks any split and wins AB at price `tauAB`).
-/
theorem not_canSplit_of_ge_splitBlock {V aO bO v : Nat} (hV : V ≥ 3)
    (hge : v ≥ splitBlock V aO bO) :
    canSplit V aO bO v = false := by
  have hk : kOf V ≥ 1 := kOf_pos hV
  unfold canSplit
  simp only [decide_eq_false_iff_not]
  intro ⟨ha, hb, hmb, hma, hsum⟩
  unfold splitBlock at hge
  simp [ha, hb] at hge
  have hcases : aO + bO ≤ v ∨ ceilDiv (mOf V * min aO bO) (kOf V) ≤ v := by omega
  rcases hcases with h1 | h2
  · omega
  · unfold ceilDiv at h2
    have hmin_gt : mOf V * min aO bO > kOf V * v := by
      if hle : aO ≤ bO then
        rw [Nat.min_eq_left hle]; exact hma
      else
        rw [Nat.min_eq_right (by omega)]; exact hmb
    have hdiv_le := Nat.div_add_mod (mOf V * min aO bO + kOf V - 1) (kOf V)
    have hmod_lt := Nat.mod_lt (mOf V * min aO bO + kOf V - 1) (by omega : kOf V > 0)
    have hmul : kOf V * ((mOf V * min aO bO + kOf V - 1) / kOf V) ≤ kOf V * v :=
      Nat.mul_le_mul_left (kOf V) h2
    omega


-- ============================================================================
-- 5. FULL MECHANISM INTERFACE OVER ARBITRARY FINITE BID LISTS (SHARED TYPE)
-- ============================================================================

abbrev BidderId := Nat
abbrev FullBid := BidderId × Bundle × Nat

def toBid (fb : FullBid) : Bid := ⟨fb.2.1, fb.2.2⟩
def toBids (fbs : List FullBid) : List Bid := fbs.map toBid

def validFullBid (V : Nat) (fb : FullBid) : Prop := 1 ≤ fb.2.2 ∧ fb.2.2 ≤ V
def validProfile (V : Nat) (bids : List FullBid) : Prop := ∀ b ∈ bids, validFullBid V b

def valOfFull (fb : FullBid) (gA gB : Bool) : Nat := valOf (toBid fb) gA gB

/-- Shared deterministic mechanism type over arbitrary finite single-minded bid lists,
    with disjoint `{A, B}` allocation `Alloc` and scaled rational payments `pay / D`. -/
structure FullMechanism (V D : Nat) where
  alloc : List FullBid → Alloc
  pay   : List FullBid → Nat → Int

/-- Utility (scaled by `D`) of a bidder with true type `tb` sitting at index `i`. -/
def agentUtil {V D : Nat} (M : FullMechanism V D) (bids : List FullBid) (i : Nat) (tb : FullBid) : Int :=
  (valOfFull tb (gotA (M.alloc bids) i) (gotB (M.alloc bids) i) : Int) * D - M.pay bids i

/-- Whether any index in `[start, start + len)` receives item A / B. -/
def anyGotA (a : Alloc) (start len : Nat) : Bool :=
  match a.winA with
  | none => false
  | some j => decide (start ≤ j ∧ j < start + len)

def anyGotB (a : Alloc) (start len : Nat) : Bool :=
  match a.winB with
  | none => false
  | some j => decide (start ≤ j ∧ j < start + len)

/-- Sum of payments over indices `[start, start + len)`. -/
def sumPays {V D : Nat} (M : FullMechanism V D) (bids : List FullBid) : Nat → Nat → Int
  | _, 0 => 0
  | start, len + 1 => M.pay bids start + sumPays M bids (start + 1) len

/-- Universal No Positive Transfers (NPT) on `FullMechanism V D`. -/
def IsNPT {V D : Nat} (M : FullMechanism V D) : Prop :=
  ∀ (bids : List FullBid), validProfile V bids → ∀ i, i < bids.length → M.pay bids i ≥ 0

/-- Universal Individual Rationality (IR) on `FullMechanism V D`. -/
def IsIR {V D : Nat} (M : FullMechanism V D) : Prop :=
  ∀ (bids : List FullBid), validProfile V bids →
    ∀ (i : Nat) (hi : i < bids.length),
      M.pay bids i ≤ (valOfFull bids[i] (gotA (M.alloc bids) i) (gotB (M.alloc bids) i) : Int) * D

/-- Universal Dominant-Strategy Incentive Compatibility (DSIC) on `FullMechanism V D`. -/
def IsDSIC {V D : Nat} (M : FullMechanism V D) : Prop :=
  ∀ (bids : List FullBid), validProfile V bids →
    ∀ (i : Nat) (hi : i < bids.length) (b' : FullBid), validFullBid V b' →
      agentUtil M bids i bids[i] ≥ agentUtil M (bids.set i b') i bids[i]

/-- Universal `1 -> s` False-Name-Proofness (FNP, all `s >= 1`) on `FullMechanism V D`:
    removing bidder `i` and appending ANY non-empty valid list of fake identities `fakes`
    cannot strictly increase bidder `i`'s quasi-linear utility. -/
def IsFNP {V D : Nat} (M : FullMechanism V D) : Prop :=
  ∀ (bids : List FullBid), validProfile V bids →
    ∀ (i : Nat) (hi : i < bids.length) (fakes : List FullBid),
      fakes ≠ [] → validProfile V fakes →
      let bids' := bids.eraseIdx i ++ fakes
      let start := (bids.eraseIdx i).length
      agentUtil M bids i bids[i] ≥
        (valOfFull bids[i] (anyGotA (M.alloc bids') start fakes.length)
                           (anyGotB (M.alloc bids') start fakes.length) : Int) * D
        - sumPays M bids' start fakes.length

/-- Total welfare achieved by allocation `a` on bid list `bids`. -/
def listWelfareAux (a : Alloc) : List FullBid → Nat → Nat
  | [], _ => 0
  | b :: bs, idx => valOfFull b (gotA a idx) (gotB a idx) + listWelfareAux a bs (idx + 1)

def totalWelfare {V D : Nat} (M : FullMechanism V D) (bids : List FullBid) : Nat :=
  listWelfareAux (M.alloc bids) bids 0

/-- Maximum bid value of kind `knd` across a bid list. -/
def maxKind (knd : Bundle) : List Bid → Nat
  | [] => 0
  | b :: bs => max (if b.kind == knd then b.val else 0) (maxKind knd bs)

/-- Optimal social welfare on a single-minded profile over `{A, B, AB}`. -/
def optWelfare (bids : List FullBid) : Nat :=
  let bs := toBids bids
  max (maxKind Bundle.AB bs) (maxKind Bundle.A bs + maxKind Bundle.B bs)

/-- Strict efficiency guarantee `totalWelfare / optWelfare > num / den` on all non-empty valid profiles. -/
def StrictlyBeatsRatio {V D : Nat} (M : FullMechanism V D) (num den : Nat) : Prop :=
  ∀ (bids : List FullBid), bids ≠ [] → validProfile V bids →
    totalWelfare M bids * den > optWelfare bids * num

-- ============================================================================
-- 6. PART I BRIDGE: `full_impossibility_forall_mech` (SHARED `FullMechanism` TYPE)
--    Zero anonymity assumption, strictly distinct BidderIds!
-- ============================================================================

theorem validProfile_cons {V : Nat} {b : FullBid} {bs : List FullBid}
    (hb : validFullBid V b) (hbs : validProfile V bs) : validProfile V (b :: bs) := by
  intro x hx
  simp only [List.mem_cons] at hx
  rcases hx with rfl | h
  · exact hb
  · exact hbs x h

theorem validProfile_nil {V : Nat} : validProfile V [] := by
  intro _ h; cases h

theorem totalWelfare_three {V D : Nat} (M : FullMechanism V D) (b0 b1 b2 : FullBid) :
    totalWelfare M [b0, b1, b2] =
      valOfFull b0 (gotA (M.alloc [b0, b1, b2]) 0) (gotB (M.alloc [b0, b1, b2]) 0) +
      valOfFull b1 (gotA (M.alloc [b0, b1, b2]) 1) (gotB (M.alloc [b0, b1, b2]) 1) +
      valOfFull b2 (gotA (M.alloc [b0, b1, b2]) 2) (gotB (M.alloc [b0, b1, b2]) 2) := by
  simp [totalWelfare, listWelfareAux, Nat.add_assoc]

/-- Helper: given any `idR`, `M` obeying `IsIR ∧ IsDSIC ∧ StrictlyBeatsRatio (2k+1)/(3k+1)`
    forces the 3-bidder profile `[(idR, AB, m), (10, B, m), (20, A, m)]` to split `(A->2, B->1)`
    with `pay 1 + pay 2 ≤ 2 * k * D`. -/
theorem full_core_split_payment_bound
    (V D : Nat) (hV : V ≥ 3) (_hD : D ≥ 1) (M : FullMechanism V D)
    (hir : IsIR M) (hdsic : IsDSIC M)
    (heff : StrictlyBeatsRatio M (2 * kOf V + 1) (3 * kOf V + 1))
    (idR : BidderId) :
    let m := mOf V
    let k := kOf V
    let P3 : List FullBid := [(idR, Bundle.AB, m), (10, Bundle.B, m), (20, Bundle.A, m)]
    (M.alloc P3).winA = some 2 ∧ (M.alloc P3).winB = some 1 ∧
    M.pay P3 1 + M.pay P3 2 ≤ 2 * (k : Int) * D := by
  intro m k P3
  have hk : k ≥ 1 := kOf_pos hV
  have hm_le : m ≤ V := mOf_le_V hV
  have hk_le : k ≤ V := by unfold k kOf; omega
  have hm_pos : 1 ≤ m := by unfold m mOf; omega
  have hvm : validFullBid V (idR, Bundle.AB, m) := ⟨hm_pos, hm_le⟩
  have hvkB : validFullBid V (10, Bundle.B, k) := ⟨hk, hk_le⟩
  have hvmB : validFullBid V (10, Bundle.B, m) := ⟨hm_pos, hm_le⟩
  have hvkA : validFullBid V (20, Bundle.A, k) := ⟨hk, hk_le⟩
  have hvmA : validFullBid V (20, Bundle.A, m) := ⟨hm_pos, hm_le⟩
  let P1 : List FullBid := [(idR, Bundle.AB, m), (10, Bundle.B, k), (20, Bundle.A, m)]
  let P2 : List FullBid := [(idR, Bundle.AB, m), (10, Bundle.B, m), (20, Bundle.A, k)]
  have hval1 : validProfile V P1 := validProfile_cons hvm (validProfile_cons hvkB (validProfile_cons hvmA validProfile_nil))
  have hval2 : validProfile V P2 := validProfile_cons hvm (validProfile_cons hvmB (validProfile_cons hvkA validProfile_nil))
  have hval3 : validProfile V P3 := validProfile_cons hvm (validProfile_cons hvmB (validProfile_cons hvmA validProfile_nil))
  have hopt1 : optWelfare P1 = m + k := by
    simp [optWelfare, toBids, toBid, maxKind, P1]
  have hopt2 : optWelfare P2 = m + k := by
    simp [optWelfare, toBids, toBid, maxKind, P2]; omega
  have hopt3 : optWelfare P3 = 2 * m := by
    simp [optWelfare, toBids, toBid, maxKind, P3]; omega
  have hw1 : totalWelfare M P1 = coreWelfare1 m k (M.alloc P1) := by
    rw [totalWelfare_three]; rfl
  have hw2 : totalWelfare M P2 = coreWelfare2 m k (M.alloc P2) := by
    rw [totalWelfare_three]; rfl
  have hw3 : totalWelfare M P3 = coreWelfare3 m (M.alloc P3) := by
    rw [totalWelfare_three]; rfl
  have he1 : coreWelfare1 (2 * k + 1) k (M.alloc P1) * (3 * k + 1) > ((2 * k + 1) + k) * (2 * k + 1) := by
    have h := heff P1 (by simp [P1]) hval1
    rw [hw1, hopt1] at h; exact h
  have he2 : coreWelfare2 (2 * k + 1) k (M.alloc P2) * (3 * k + 1) > ((2 * k + 1) + k) * (2 * k + 1) := by
    have h := heff P2 (by simp [P2]) hval2
    rw [hw2, hopt2] at h; exact h
  have he3 : coreWelfare3 (2 * k + 1) (M.alloc P3) * (3 * k + 1) > (2 * (2 * k + 1)) * (2 * k + 1) := by
    have h := heff P3 (by simp [P3]) hval3
    rw [hw3, hopt3] at h; exact h
  have hs1 := p1_forced_split hk (M.alloc P1) he1
  have hs2 := p2_forced_split hk (M.alloc P2) he2
  have hs3 := p3_forced_split hk (M.alloc P3) he3
  have hir1 := hir P1 hval1 1 (by simp [P1])
  have hir2 := hir P2 hval2 2 (by simp [P2])
  have hds1 := hdsic P3 hval3 1 (by simp [P3]) (10, Bundle.B, k) hvkB
  have hds2 := hdsic P3 hval3 2 (by simp [P3]) (20, Bundle.A, k) hvkA
  have hset1 : P3.set 1 (10, Bundle.B, k) = P1 := rfl
  have hset2 : P3.set 2 (20, Bundle.A, k) = P2 := rfl
  rw [hset1] at hds1
  rw [hset2] at hds2
  have hg1 : gotB (M.alloc P1) 1 = true := by simp [gotB, hs1.2]
  have hg2 : gotA (M.alloc P2) 2 = true := by simp [gotA, hs2.1]
  have hg3A : gotA (M.alloc P3) 2 = true := by simp [gotA, hs3.1]
  have hg3B : gotB (M.alloc P3) 1 = true := by simp [gotB, hs3.2]
  dsimp only [P1, P2, P3, agentUtil, valOfFull, toBid, valOf] at hir1 hir2 hds1 hds2 hg1 hg2 hg3A hg3B
  simp only [List.getElem_cons_zero, List.getElem_cons_succ, hg1, hg2, hg3A, hg3B, ↓reduceIte] at hir1 hir2 hds1 hds2
  refine ⟨hs3.1, hs3.2, ?_⟩
  dsimp only [P3]
  have h2k : 2 * (k : Int) * D = (k : Int) * D + (k : Int) * D := by rw [Int.mul_assoc]; omega
  omega

/--
  MAIN THEOREM 1 — UNIVERSAL IMPOSSIBILITY ON `FullMechanism V D`:
  For EVERY integer valuation cap `V >= 3`, EVERY payment scale `D >= 1`, and EVERY
  deterministic mechanism `M : FullMechanism V D` over arbitrary finite single-minded
  bid lists obeying universal `IsNPT`, `IsIR`, `IsDSIC`, and `IsFNP`:
  `M` CANNOT strictly beat worst-case efficiency `(2 * kOf V + 1) / (3 * kOf V + 1)`.
  (Explicitly lifts universal `FullMechanism` predicates onto `CoreMechanism` and invokes
  `fnp_staircase_impossibility_forall_V`, using strictly distinct BidderIds `0, 1` and
  requiring ZERO anonymity!)
-/
theorem full_impossibility_forall_mech
    (V D : Nat) (hV : V ≥ 3) (hD : D ≥ 1)
    (M : FullMechanism V D)
    (hnpt : IsNPT M) (hir : IsIR M) (hdsic : IsDSIC M) (hfnp : IsFNP M)
    (heff : StrictlyBeatsRatio M (2 * kOf V + 1) (3 * kOf V + 1)) :
    False := by
  let m := mOf V
  let k := kOf V
  have hk : k ≥ 1 := kOf_pos hV
  have hm_le : m ≤ V := mOf_le_V hV
  have hm_pos : 1 ≤ m := by unfold m mOf; omega
  let P0 : List FullBid := [(0, Bundle.AB, m), (1, Bundle.AB, m)]
  let fakes : List FullBid := [(10, Bundle.B, m), (20, Bundle.A, m)]
  have hval0 : validProfile V P0 :=
    validProfile_cons ⟨hm_pos, hm_le⟩ (validProfile_cons ⟨hm_pos, hm_le⟩ validProfile_nil)
  have hvalF : validProfile V fakes :=
    validProfile_cons ⟨hm_pos, hm_le⟩ (validProfile_cons ⟨hm_pos, hm_le⟩ validProfile_nil)
  -- For bidder 0: rival is id=1 -> P0.eraseIdx 0 ++ fakes = [(1, AB, m), (10, B, m), (20, A, m)]
  have hb0 := full_core_split_payment_bound V D hV hD M hir hdsic heff 1
  -- For bidder 1: rival is id=0 -> P0.eraseIdx 1 ++ fakes = [(0, AB, m), (10, B, m), (20, A, m)]
  have hb1 := full_core_split_payment_bound V D hV hD M hir hdsic heff 0
  have hnpt0 := hnpt P0 hval0 0 (by simp [P0])
  have hnpt1 := hnpt P0 hval0 1 (by simp [P0])
  have hf0 := hfnp P0 hval0 0 (by simp [P0]) fakes (by simp [fakes]) hvalF
  have hf1 := hfnp P0 hval0 1 (by simp [P0]) fakes (by simp [fakes]) hvalF
  -- Evaluate `anyGotA`, `anyGotB`, `sumPays` on both split outcomes
  have her0 : P0.eraseIdx 0 ++ fakes = [(1, Bundle.AB, m), (10, Bundle.B, m), (20, Bundle.A, m)] := rfl
  have her1 : P0.eraseIdx 1 ++ fakes = [(0, Bundle.AB, m), (10, Bundle.B, m), (20, Bundle.A, m)] := rfl
  have hlen0 : (P0.eraseIdx 0).length = 1 := rfl
  have hlen1 : (P0.eraseIdx 1).length = 1 := rfl
  dsimp only [P0, agentUtil, valOfFull, toBid, valOf] at hf0 hf1
  rw [her0, hlen0] at hf0
  rw [her1, hlen1] at hf1
  have ha0 : anyGotA (M.alloc [(1, Bundle.AB, m), (10, Bundle.B, m), (20, Bundle.A, m)]) 1 2 = true := by
    unfold anyGotA; rw [hb0.1]; decide
  have hb0g : anyGotB (M.alloc [(1, Bundle.AB, m), (10, Bundle.B, m), (20, Bundle.A, m)]) 1 2 = true := by
    unfold anyGotB; rw [hb0.2.1]; decide
  have ha1 : anyGotA (M.alloc [(0, Bundle.AB, m), (10, Bundle.B, m), (20, Bundle.A, m)]) 1 2 = true := by
    unfold anyGotA; rw [hb1.1]; decide
  have hb1g : anyGotB (M.alloc [(0, Bundle.AB, m), (10, Bundle.B, m), (20, Bundle.A, m)]) 1 2 = true := by
    unfold anyGotB; rw [hb1.2.1]; decide
  have hsp0 : sumPays M [(1, Bundle.AB, m), (10, Bundle.B, m), (20, Bundle.A, m)] 1 2 =
      M.pay [(1, Bundle.AB, m), (10, Bundle.B, m), (20, Bundle.A, m)] 1 +
      M.pay [(1, Bundle.AB, m), (10, Bundle.B, m), (20, Bundle.A, m)] 2 := by
    simp [sumPays]
  have hsp1 : sumPays M [(0, Bundle.AB, m), (10, Bundle.B, m), (20, Bundle.A, m)] 1 2 =
      M.pay [(0, Bundle.AB, m), (10, Bundle.B, m), (20, Bundle.A, m)] 1 +
      M.pay [(0, Bundle.AB, m), (10, Bundle.B, m), (20, Bundle.A, m)] 2 := by
    simp [sumPays]
  have hfl : fakes.length = 2 := rfl
  rw [hfl] at hf0 hf1
  simp only [List.getElem_cons_zero, List.getElem_cons_succ, ha0, hb0g, ha1, hb1g, Bool.and_true, ite_true] at hf0 hf1
  rw [hsp0] at hf0
  rw [hsp1] at hf1
  -- Gap identity: m * D = 2 * k * D + D > 2 * k * D
  have hgap : (m : Int) * D = 2 * (k : Int) * D + D := by
    have hM : (m : Int) = 2 * (k : Int) + 1 := by unfold m mOf; omega
    rw [hM, Int.add_mul, Int.one_mul]
  -- At least one of bidder 0 or bidder 1 fails to win AB in P0
  have hloser : (gotA (M.alloc P0) 0 && gotB (M.alloc P0) 0) = false ∨
                (gotA (M.alloc P0) 1 && gotB (M.alloc P0) 1) = false := by
    unfold gotA gotB
    cases (M.alloc P0).winA with
    | none => left; simp
    | some j =>
      if hj : j = 0 then right; subst hj; simp else left; simp [hj]
  have hb0p := hb0.2.2
  have hb1p := hb1.2.2
  dsimp only [P0, m, k] at hf0 hf1 hnpt0 hnpt1 hgap hb0p hb1p hloser
  rcases hloser with hl0 | hl1
  · simp only [hl0, Bool.false_eq_true, ↓reduceIte] at hf0; omega
  · simp only [hl1, Bool.false_eq_true, ↓reduceIte] at hf1; omega

-- ============================================================================
-- 7. PART II BRIDGE: `mechPinchFull` INHABITS `FullMechanism V 1` WITH
--    UNIVERSAL NPT, IR, DSIC, 1->s FNP, AND EXACT STAIRCASE TIGHTNESS!
-- ============================================================================

def mechPinchFull (V : Nat) : FullMechanism V 1 where
  alloc := fun bids => (mechPinch V (toBids bids)).1
  pay   := fun bids i => ((mechPinch V (toBids bids)).2.getD i 0 : Int)

-- ---- 7A. Exact structural specification of `top2Kind` on arbitrary bid lists ----

def maxKindExcept (knd : Bundle) (skip : Nat) : List Bid → Nat → Nat
  | [], _ => 0
  | b :: bs, idx =>
    max (if idx ≠ skip ∧ b.kind == knd then b.val else 0) (maxKindExcept knd skip bs (idx + 1))

def top2Step (knd : Bundle) (acc : Nat × Option Nat × Nat) (item : Bid × Nat) : Nat × Option Nat × Nat :=
  let (v1, i1, v2) := acc
  let (b, idx) := item
  if b.kind == knd then
    if b.val > v1 then (b.val, some idx, v1)
    else if b.val > v2 then (v1, i1, b.val)
    else (v1, i1, v2)
  else (v1, i1, v2)

theorem foldl_max_ge {α : Type} (f : α → Nat) (l : List α) (m : Nat) :
    m ≤ l.foldl (fun acc x => max acc (f x)) m := by
  induction l generalizing m with
  | nil => exact Nat.le_refl m
  | cons x xs ih =>
    simp only [List.foldl_cons]
    exact Nat.le_trans (Nat.le_max_left m (f x)) (ih (max m (f x)))

theorem top2_never_returns_idx (knd : Bundle) (idx : Nat) (l : List (Bid × Nat))
    (a c : Nat) (i0 : Option Nat) (hi0 : i0 ≠ some idx) (hnw : ∀ z ∈ l, z.2 ≠ idx) :
    (l.foldl (top2Step knd) (a, i0, c)).2.1 ≠ some idx := by
  induction l generalizing a c i0 with
  | nil => exact hi0
  | cons w ws ih =>
    simp only [List.foldl_cons]
    unfold top2Step
    have hws : ∀ z ∈ ws, z.2 ≠ idx := fun z hz => hnw z (List.mem_cons_of_mem _ hz)
    by_cases hk : (w.1.kind == knd) = true
    · simp only [hk, ↓reduceIte]
      by_cases hgt : w.1.val > a
      · simp only [hgt, ↓reduceIte]
        have hne : some w.2 ≠ some idx := by
          intro h; cases h; exact hnw w (List.mem_cons_self ..) rfl
        exact ih w.1.val a (some w.2) hne hws
      · simp only [hgt, ↓reduceIte]
        by_cases hgt2 : w.1.val > c
        · simp only [hgt2, ↓reduceIte]; exact ih a w.1.val i0 hi0 hws
        · simp only [hgt2, ↓reduceIte]; exact ih a c i0 hi0 hws
    · simp only [hk, Bool.false_eq_true, ↓reduceIte]; exact ih a c i0 hi0 hws

theorem top2_stay_val (knd : Bundle) (idx : Nat) (l : List (Bid × Nat))
    (x c : Nat) (hne_l : ∀ q ∈ l, q.2 ≠ idx)
    (hstay : (l.foldl (top2Step knd) (x, some idx, c)).2.1 = some idx) :
    (l.foldl (top2Step knd) (x, some idx, c)).1 = x := by
  induction l generalizing x c with
  | nil => rfl
  | cons y ys ih =>
    simp only [List.foldl_cons] at hstay ⊢
    unfold top2Step at hstay ⊢
    have hys : ∀ z ∈ ys, z.2 ≠ idx := fun z hz => hne_l z (List.mem_cons_of_mem _ hz)
    by_cases hk : (y.1.kind == knd) = true
    · simp only [hk, ↓reduceIte] at hstay ⊢
      by_cases hgt : y.1.val > x
      · simp only [hgt, ↓reduceIte] at hstay
        have hne : some y.2 ≠ some idx := by
          intro h; cases h; exact hne_l y (List.mem_cons_self ..) rfl
        exact absurd hstay (top2_never_returns_idx knd idx ys y.1.val x (some y.2) hne hys)
      · simp only [hgt, ↓reduceIte] at hstay ⊢
        by_cases hgt2 : y.1.val > c
        · simp only [hgt2, ↓reduceIte] at hstay ⊢; exact ih x y.1.val hys hstay
        · simp only [hgt2, ↓reduceIte] at hstay ⊢; exact ih x c hys hstay
    · simp only [hk, Bool.false_eq_true, ↓reduceIte] at hstay ⊢; exact ih x c hys hstay

theorem foldl_max_congr_ne (knd : Bundle) (idx : Nat) (l : List (Bid × Nat)) (a : Nat)
    (hnz : ∀ z ∈ l, z.2 ≠ idx) :
    l.foldl (fun m x => max m (if x.1.kind == knd then x.1.val else 0)) a =
    l.foldl (fun m x => max m (if x.2 ≠ idx ∧ x.1.kind == knd then x.1.val else 0)) a := by
  induction l generalizing a with
  | nil => rfl
  | cons z zs ih =>
    have hne : z.2 ≠ idx := hnz z (List.mem_cons_self ..)
    simp only [List.foldl_cons]
    have hif : (if z.2 ≠ idx ∧ z.1.kind == knd then z.1.val else 0) =
               (if z.1.kind == knd then z.1.val else 0) := by
      simp [hne]
    rw [hif]
    exact ih (max a (if z.1.kind == knd then z.1.val else 0)) (fun w hw => hnz w (List.mem_cons_of_mem _ hw))

/-- General foldl invariant for `top2Kind`: tracks `(v1, i1, v2)` over prefix + suffix cleanly. -/
theorem foldl_top2_spec (knd : Bundle) (xs : List (Bid × Nat)) (v1 : Nat) (i1 : Option Nat) (v2 : Nat)
    (hord : v2 ≤ v1)
    (hnone : v1 = 0 ↔ i1 = none)
    (hidx_fresh : ∀ p ∈ xs, ∀ j, i1 = some j → j ≠ p.2)
    (hdist : xs.Pairwise (fun p q => p.2 ≠ q.2))
    (hpos : ∀ p ∈ xs, p.1.val ≥ 1) :
    let res := xs.foldl (top2Step knd) (v1, i1, v2)
    res.2.2 ≤ res.1 ∧
    (res.1 = 0 ↔ res.2.1 = none) ∧
    res.1 = xs.foldl (fun m p => max m (if p.1.kind == knd then p.1.val else 0)) v1 ∧
    (res.2.1 = i1 ∨ ∃ p ∈ xs, res.2.1 = some p.2 ∧ p.1.kind = knd ∧ p.1.val = res.1) ∧
    (∀ p ∈ xs, p.1.kind = knd → res.2.1 ≠ some p.2 → p.1.val ≤ res.2.2) ∧
    (res.2.1 ≠ i1 → v1 ≤ res.2.2) ∧
    (res.2.1 = i1 → res.2.2 = xs.foldl (fun m p => max m (if p.1.kind == knd then p.1.val else 0)) v2) ∧
    (∀ p ∈ xs, res.2.1 = some p.2 →
      res.2.2 = xs.foldl (fun m q => max m (if q.2 ≠ p.2 ∧ q.1.kind == knd then q.1.val else 0)) v1) := by
  induction xs generalizing v1 i1 v2 with
  | nil =>
    refine ⟨hord, hnone, rfl, Or.inl rfl, (fun _ h => by cases h),
            (fun h => absurd rfl h), (fun _ => rfl), (fun _ h => by cases h)⟩
  | cons p ps ih =>
    rcases p with ⟨b, idx⟩
    have hpw : (∀ q ∈ ps, idx ≠ q.2) ∧ ps.Pairwise (fun a c => a.2 ≠ c.2) := List.pairwise_cons.mp hdist
    have hbpos : b.val ≥ 1 := hpos (b, idx) (List.mem_cons_self ..)
    have hps_pos : ∀ q ∈ ps, q.1.val ≥ 1 := fun q hq => hpos q (List.mem_cons_of_mem _ hq)
    have hi1_ne_idx : ∀ j, i1 = some j → j ≠ idx := fun j hj => hidx_fresh (b, idx) (List.mem_cons_self ..) j hj
    have hi1_fresh_ps : ∀ q ∈ ps, ∀ j, i1 = some j → j ≠ q.2 := fun q hq j hj => hidx_fresh q (List.mem_cons_of_mem _ hq) j hj
    simp only [List.foldl_cons]
    by_cases hknd : b.kind = knd
    · have hbk : (b.kind == knd) = true := by simp [hknd]
      by_cases hgt1 : b.val > v1
      · have hstep : top2Step knd (v1, i1, v2) (b, idx) = (b.val, some idx, v1) := by
          unfold top2Step; simp [hbk, hgt1]
        rw [hstep]
        have hrec := ih b.val (some idx) v1 (by omega)
          (by constructor <;> intro h <;> simp_all <;> omega)
          (fun q hq j hj => by cases hj; exact hpw.1 q hq)
          hpw.2 hps_pos
        rcases hrec with ⟨r1, r2, r3, r4, r5, r6, r7, r8⟩
        refine ⟨r1, r2, ?_, ?_, ?_, ?_, ?_, ?_⟩
        · rw [hbk]; simp only [↓reduceIte, show max v1 b.val = b.val by omega]; exact r3
        · rcases r4 with hkeep | ⟨q, hq, hq1, hq2, hq3⟩
          · right; exact ⟨(b, idx), List.mem_cons_self .., hkeep, hknd,
              (top2_stay_val knd idx ps b.val v1 (fun q hq => Ne.symm (hpw.1 q hq)) hkeep).symm⟩
          · right; exact ⟨q, List.mem_cons_of_mem _ hq, hq1, hq2, hq3⟩
        · intro q hq hqk hqne
          simp only [List.mem_cons] at hq
          rcases hq with rfl | hqps
          · exact r6 hqne
          · exact r5 q hqps hqk hqne
        · intro _
          by_cases hst : (ps.foldl (top2Step knd) (b.val, some idx, v1)).2.1 = some idx
          · rw [r7 hst]; exact foldl_max_ge (fun x : Bid × Nat => if x.1.kind == knd then x.1.val else 0) ps v1
          · exact Nat.le_trans (by omega) (r6 hst)
        · intro heq
          exfalso
          rcases r4 with hkeep | ⟨q, hq, hq1, _, _⟩
          · rw [heq] at hkeep; cases i1 with
            | none => cases hkeep
            | some j => exact hi1_ne_idx j rfl (Option.some.inj hkeep)
          · rw [heq] at hq1; cases i1 with
            | none => cases hq1
            | some j => exact hi1_fresh_ps q hq j rfl (Option.some.inj hq1)
        · intro q hq hqwin
          simp only [List.mem_cons] at hq
          rcases hq with rfl | hqps
          · rw [r7 hqwin]
            simp only [ne_eq, not_true_eq_false, false_and, ↓reduceIte, Nat.max_zero]
            exact foldl_max_congr_ne knd idx ps v1 (fun z hz => Ne.symm (hpw.1 z hz))
          · rw [r8 q hqps hqwin]
            have hne_q : idx ≠ q.2 := hpw.1 q hqps
            simp only [hne_q, ne_eq, not_false_eq_true, hbk, and_self, ↓reduceIte, show max v1 b.val = b.val by omega]
      · have hstep : top2Step knd (v1, i1, v2) (b, idx) = (v1, i1, max v2 b.val) := by
          unfold top2Step; simp [hbk, hgt1]; split <;> simp <;> omega
        rw [hstep]
        have hrec := ih v1 i1 (max v2 b.val) (by omega) hnone hi1_fresh_ps hpw.2 hps_pos
        rcases hrec with ⟨r1, r2, r3, r4, r5, r6, r7, r8⟩
        refine ⟨r1, r2, ?_, ?_, ?_, ?_, ?_, ?_⟩
        · rw [hbk]; simp only [↓reduceIte, show max v1 b.val = v1 by omega]; exact r3
        · rcases r4 with hkeep | ⟨q, hq, hq1, hq2, hq3⟩
          · left; exact hkeep
          · right; exact ⟨q, List.mem_cons_of_mem _ hq, hq1, hq2, hq3⟩
        · intro q hq hqk hqne
          simp only [List.mem_cons] at hq
          rcases hq with rfl | hqps
          · by_cases hst : (ps.foldl (top2Step knd) (v1, i1, max v2 b.val)).2.1 = i1
            · rw [r7 hst]
              have hle := foldl_max_ge (fun x : Bid × Nat => if x.1.kind == knd then x.1.val else 0) ps (max v2 b.val)
              exact Nat.le_trans (Nat.le_max_right v2 b.val) hle
            · exact Nat.le_trans (by omega : b.val ≤ v1) (r6 hst)
          · exact r5 q hqps hqk hqne
        · exact r6
        · intro hst; rw [r7 hst]; rw [hbk]; simp only [↓reduceIte]
        · intro q hq hqwin
          simp only [List.mem_cons] at hq
          rcases hq with rfl | hqps
          · exfalso
            rcases r4 with hkeep | ⟨z, hz, hz1, _, _⟩
            · rw [hqwin] at hkeep; exact hi1_ne_idx idx hkeep.symm rfl
            · rw [hqwin] at hz1; exact hpw.1 z hz (Option.some.inj hz1)
          · rw [r8 q hqps hqwin]
            have hne_q : idx ≠ q.2 := hpw.1 q hqps
            simp only [hne_q, ne_eq, not_false_eq_true, hbk, and_self, ↓reduceIte, show max v1 b.val = v1 by omega]
    · have hbk : (b.kind == knd) = false := by simp [hknd]
      have hstep : top2Step knd (v1, i1, v2) (b, idx) = (v1, i1, v2) := by
        unfold top2Step; simp [hbk]
      rw [hstep]
      have hrec := ih v1 i1 v2 hord hnone hi1_fresh_ps hpw.2 hps_pos
      rcases hrec with ⟨r1, r2, r3, r4, r5, r6, r7, r8⟩
      refine ⟨r1, r2, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · rw [hbk]; simp only [Bool.false_eq_true, ↓reduceIte, Nat.max_zero]; exact r3
      · rcases r4 with hkeep | ⟨q, hq, hq1, hq2, hq3⟩
        · left; exact hkeep
        · right; exact ⟨q, List.mem_cons_of_mem _ hq, hq1, hq2, hq3⟩
      · intro q hq hqk hqne
        simp only [List.mem_cons] at hq
        rcases hq with rfl | hqps
        · exact absurd hqk hknd
        · exact r5 q hqps hqk hqne
      · exact r6
      · intro hst; rw [r7 hst]; rw [hbk]; simp only [Bool.false_eq_true, ↓reduceIte, Nat.max_zero]
      · intro q hq hqwin
        simp only [List.mem_cons] at hq
        rcases hq with rfl | hqps
        · exfalso
          rcases r4 with hkeep | ⟨z, hz, hz1, _, _⟩
          · rw [hqwin] at hkeep; exact hi1_ne_idx idx hkeep.symm rfl
          · rw [hqwin] at hz1; exact hpw.1 z hz (Option.some.inj hz1)
        · rw [r8 q hqps hqwin]; rw [hbk]; simp only [Bool.false_eq_true, and_false, ↓reduceIte, Nat.max_zero]

-- Helper lemmas relating `zipIdx` and `maxKind` / `maxKindExcept`
theorem zipIdx_pairwise_ne (bs : List Bid) (k : Nat) :
    (bs.zipIdx k).Pairwise (fun p q => p.2 ≠ q.2) := by
  induction bs generalizing k with
  | nil => simp
  | cons b bs ih =>
    simp only [List.zipIdx_cons, List.pairwise_cons]
    refine ⟨?_, ih (k + 1)⟩
    intro q hq
    have hge : ∀ (l : List Bid) (m : Nat) (x : Bid × Nat), x ∈ l.zipIdx m → m ≤ x.2 := by
      intro l
      induction l with
      | nil => intro _ _ h; cases h
      | cons a as iha =>
        intro m x hx
        simp only [List.zipIdx_cons, List.mem_cons] at hx
        rcases hx with rfl | hrest
        · exact Nat.le_refl _
        · exact Nat.le_trans (Nat.le_succ _) (iha (m + 1) x hrest)
    have := hge bs (k + 1) q hq
    omega

theorem mem_zipIdx_iff (bs : List Bid) (k : Nat) (p : Bid × Nat) :
    p ∈ bs.zipIdx k ↔ ∃ (_h : p.2 ≥ k) (hlt : p.2 - k < bs.length), bs[p.2 - k] = p.1 := by
  induction bs generalizing k with
  | nil =>
    simp only [List.zipIdx_nil, List.not_mem_nil, false_iff, not_exists, List.length_nil]
    intro _ hlt; omega
  | cons b bs ih =>
    simp only [List.zipIdx_cons, List.mem_cons]
    constructor
    · intro h
      rcases h with rfl | hrest
      · exact ⟨Nat.le_refl _, by simp, by simp⟩
      · rcases (ih (k + 1)).mp hrest with ⟨hge, hlt, heq⟩
        refine ⟨by omega, by simp; omega, ?_⟩
        have hsub : p.2 - k = (p.2 - (k + 1)) + 1 := by omega
        simp [hsub, heq]
    · rintro ⟨hge, hlt, heq⟩
      by_cases h0 : p.2 = k
      · left
        have hsub : p.2 - k = 0 := by omega
        simp [hsub] at heq
        rcases p with ⟨b', i'⟩
        simp at h0 heq; subst h0; subst heq; rfl
      · right
        apply (ih (k + 1)).mpr
        refine ⟨by omega, by simp at hlt; omega, ?_⟩
        have hsub : p.2 - k = (p.2 - (k + 1)) + 1 := by omega
        simp [hsub] at heq
        exact heq

theorem foldl_max_zipIdx (knd : Bundle) (bs : List Bid) (k acc : Nat) :
    (bs.zipIdx k).foldl (fun m p => max m (if p.1.kind == knd then p.1.val else 0)) acc =
    max acc (maxKind knd bs) := by
  induction bs generalizing k acc with
  | nil => simp [maxKind]
  | cons b bs ih =>
    simp only [List.zipIdx_cons, List.foldl_cons, maxKind]
    rw [ih (k + 1), Nat.max_assoc]

theorem foldl_max_except_zipIdx (knd : Bundle) (skip : Nat) (bs : List Bid) (k acc : Nat) :
    (bs.zipIdx k).foldl (fun m p => max m (if p.2 ≠ skip ∧ p.1.kind == knd then p.1.val else 0)) acc =
    max acc (maxKindExcept knd skip bs k) := by
  induction bs generalizing k acc with
  | nil => simp [maxKindExcept]
  | cons b bs ih =>
    simp only [List.zipIdx_cons, List.foldl_cons, maxKindExcept]
    rw [ih (k + 1), Nat.max_assoc]

/-- Master specification of `top2Kind knd bs` for any list of positive-valued bids `bs`. -/
theorem top2Kind_spec (knd : Bundle) (bs : List Bid) (hpos : ∀ b ∈ bs, b.val ≥ 1) :
    (top2Kind knd bs).2.2 ≤ (top2Kind knd bs).1 ∧
    ((top2Kind knd bs).1 = 0 ↔ (top2Kind knd bs).2.1 = none) ∧
    (top2Kind knd bs).1 = maxKind knd bs ∧
    (∀ j, (top2Kind knd bs).2.1 = some j →
      ∃ (hj : j < bs.length), bs[j].kind = knd ∧ bs[j].val = (top2Kind knd bs).1 ∧
        (top2Kind knd bs).2.2 = maxKindExcept knd j bs 0) ∧
    (∀ (j : Nat) (hj : j < bs.length), bs[j].kind = knd → (top2Kind knd bs).2.1 ≠ some j →
      bs[j].val ≤ (top2Kind knd bs).2.2) := by
  have hfold_eq : top2Kind knd bs = (bs.zipIdx 0).foldl (top2Step knd) (0, none, 0) := rfl
  rw [hfold_eq]
  have hpos_z : ∀ p ∈ bs.zipIdx 0, p.1.val ≥ 1 := by
    intro p hp
    rcases (mem_zipIdx_iff bs 0 p).mp hp with ⟨_, hlt, heq⟩
    simp only [Nat.sub_zero] at hlt heq
    rw [← heq]; exact hpos bs[p.2] (List.getElem_mem hlt)
  have hsp := foldl_top2_spec knd (bs.zipIdx 0) 0 none 0 (Nat.le_refl 0)
    (by simp) (fun _ _ _ h => by cases h) (zipIdx_pairwise_ne bs 0) hpos_z
  rcases hsp with ⟨h1, h2, h3, h4, h5, _, _, h8⟩
  rw [foldl_max_zipIdx, Nat.zero_max] at h3
  refine ⟨h1, h2, h3, ?_, ?_⟩
  · intro j hj
    rcases h4 with hnone | ⟨p, hp, hp1, hpk, hpv⟩
    · rw [hj] at hnone; cases hnone
    · rcases (mem_zipIdx_iff bs 0 p).mp hp with ⟨_, hlt, heq⟩
      simp only [Nat.sub_zero] at hlt heq
      rw [hj] at hp1; cases hp1
      have hm := h8 p hp hj
      rw [foldl_max_except_zipIdx, Nat.zero_max] at hm
      exact ⟨hlt, by rw [heq]; exact hpk, by rw [heq]; exact hpv, hm⟩
  · intro j hj hjk hne
    have hmem : (bs[j], j) ∈ bs.zipIdx 0 := (mem_zipIdx_iff bs 0 (bs[j], j)).mpr ⟨Nat.zero_le _, by simp [hj], by simp⟩
    exact h5 (bs[j], j) hmem hjk hne

theorem map_eraseIdx {α β : Type} (f : α → β) (l : List α) (i : Nat) :
    (l.eraseIdx i).map f = (l.map f).eraseIdx i := by
  induction l generalizing i with
  | nil => simp
  | cons x xs ih =>
    cases i with
    | zero => simp
    | succ i' => simp [ih i']

theorem eraseIdx_set_self {α : Type} (l : List α) (i : Nat) (x : α) :
    (l.set i x).eraseIdx i = l.eraseIdx i := by
  induction l generalizing i with
  | nil => simp
  | cons a as ih =>
    cases i with
    | zero => simp
    | succ i' => simp [ih i']

-- ---- 7B. List welfare & maxKind helpers ----

theorem listWelfareAux_eq_ite (a : Alloc) (bids : List FullBid) (k : Nat)
    (hdisjA : ∀ j, a.winA = some j → j < k ∨ j ≥ k + bids.length)
    (hdisjB : ∀ j, a.winB = some j → j < k ∨ j ≥ k + bids.length) :
    listWelfareAux a bids k = 0 := by
  induction bids generalizing k with
  | nil => rfl
  | cons b bs ih =>
    unfold listWelfareAux
    have hA : gotA a k = false := by
      unfold gotA; cases h : a.winA with
      | none => rfl
      | some j => have := hdisjA j h; simp only [List.length_cons] at this; simp; omega
    have hB : gotB a k = false := by
      unfold gotB; cases h : a.winB with
      | none => rfl
      | some j => have := hdisjB j h; simp only [List.length_cons] at this; simp; omega
    have hv0 : valOfFull b false false = 0 := by unfold valOfFull toBid valOf; cases b.2.1 <;> rfl
    rw [hA, hB, hv0]
    have hrest := ih (k + 1)
      (fun j hj => by have := hdisjA j hj; simp at this; omega)
      (fun j hj => by have := hdisjB j hj; simp at this; omega)
    omega

theorem listWelfareAux_single_A (j : Nat) (bids : List FullBid) (k : Nat)
    (hj1 : k ≤ j) (hj2 : j < k + bids.length) :
    listWelfareAux ⟨some j, none⟩ bids k = valOfFull bids[j - k] true false := by
  induction bids generalizing k with
  | nil => simp at hj2; omega
  | cons b bs ih =>
    unfold listWelfareAux
    by_cases heq : j = k
    · subst heq
      have hA : gotA ⟨some j, none⟩ j = true := by simp [gotA]
      have hB : gotB ⟨some j, none⟩ j = false := by simp [gotB]
      rw [hA, hB]
      have hrest := listWelfareAux_eq_ite ⟨some j, none⟩ bs (j + 1)
        (fun x hx => by cases hx; left; omega) (fun _ h => by cases h)
      simp [hrest]
    · have hA : gotA ⟨some j, none⟩ k = false := by unfold gotA; simp [heq]
      have hB : gotB ⟨some j, none⟩ k = false := by simp [gotB]
      have hv0 : valOfFull b false false = 0 := by unfold valOfFull toBid valOf; cases b.2.1 <;> rfl
      rw [hA, hB, hv0]
      have hrest := ih (k + 1) (by omega) (by simp at hj2; omega)
      have hsub : j - k = (j - (k + 1)) + 1 := by omega
      simp [hrest, hsub]

theorem listWelfareAux_single_B (j : Nat) (bids : List FullBid) (k : Nat)
    (hj1 : k ≤ j) (hj2 : j < k + bids.length) :
    listWelfareAux ⟨none, some j⟩ bids k = valOfFull bids[j - k] false true := by
  induction bids generalizing k with
  | nil => simp at hj2; omega
  | cons b bs ih =>
    unfold listWelfareAux
    by_cases heq : j = k
    · subst heq
      have hA : gotA ⟨none, some j⟩ j = false := by simp [gotA]
      have hB : gotB ⟨none, some j⟩ j = true := by simp [gotB]
      rw [hA, hB]
      have hrest := listWelfareAux_eq_ite ⟨none, some j⟩ bs (j + 1)
        (fun _ h => by cases h) (fun x hx => by cases hx; left; omega)
      simp [hrest]
    · have hA : gotA ⟨none, some j⟩ k = false := by simp [gotA]
      have hB : gotB ⟨none, some j⟩ k = false := by unfold gotB; simp [heq]
      have hv0 : valOfFull b false false = 0 := by unfold valOfFull toBid valOf; cases b.2.1 <;> rfl
      rw [hA, hB, hv0]
      have hrest := ih (k + 1) (by omega) (by simp at hj2; omega)
      have hsub : j - k = (j - (k + 1)) + 1 := by omega
      simp [hrest, hsub]

theorem listWelfareAux_single_AB (j : Nat) (bids : List FullBid) (k : Nat)
    (hj1 : k ≤ j) (hj2 : j < k + bids.length) :
    listWelfareAux ⟨some j, some j⟩ bids k = valOfFull bids[j - k] true true := by
  induction bids generalizing k with
  | nil => simp at hj2; omega
  | cons b bs ih =>
    unfold listWelfareAux
    by_cases heq : j = k
    · subst heq
      have hA : gotA ⟨some j, some j⟩ j = true := by simp [gotA]
      have hB : gotB ⟨some j, some j⟩ j = true := by simp [gotB]
      rw [hA, hB]
      have hrest := listWelfareAux_eq_ite ⟨some j, some j⟩ bs (j + 1)
        (fun x hx => by cases hx; left; omega) (fun x hx => by cases hx; left; omega)
      simp [hrest]
    · have hA : gotA ⟨some j, some j⟩ k = false := by unfold gotA; simp [heq]
      have hB : gotB ⟨some j, some j⟩ k = false := by unfold gotB; simp [heq]
      have hv0 : valOfFull b false false = 0 := by unfold valOfFull toBid valOf; cases b.2.1 <;> rfl
      rw [hA, hB, hv0]
      have hrest := ih (k + 1) (by omega) (by simp at hj2; omega)
      have hsub : j - k = (j - (k + 1)) + 1 := by omega
      simp [hrest, hsub]

theorem listWelfareAux_split (iA iB : Nat) (hne : iA ≠ iB) (bids : List FullBid) (k : Nat)
    (hA1 : k ≤ iA) (hA2 : iA < k + bids.length)
    (hB1 : k ≤ iB) (hB2 : iB < k + bids.length) :
    listWelfareAux ⟨some iA, some iB⟩ bids k =
      valOfFull bids[iA - k] true false + valOfFull bids[iB - k] false true := by
  induction bids generalizing k with
  | nil => simp at hA2; omega
  | cons b bs ih =>
    unfold listWelfareAux
    by_cases heqA : iA = k
    · subst heqA
      have hA : gotA ⟨some iA, some iB⟩ iA = true := by simp [gotA]
      have hB : gotB ⟨some iA, some iB⟩ iA = false := by unfold gotB; simp [Ne.symm hne]
      rw [hA, hB]
      have hrest : listWelfareAux ⟨some iA, some iB⟩ bs (iA + 1) = listWelfareAux ⟨none, some iB⟩ bs (iA + 1) := by
        have hcongr : ∀ l m, m > iA → listWelfareAux ⟨some iA, some iB⟩ l m = listWelfareAux ⟨none, some iB⟩ l m := by
          intro l
          induction l with
          | nil => intros; rfl
          | cons x xs ihx =>
            intro m hm
            unfold listWelfareAux
            have h1 : gotA ⟨some iA, some iB⟩ m = false := by
              unfold gotA
              cases h : (some iA == some m) with
              | false => rfl
              | true => have := Option.some.inj (beq_iff_eq.mp h); omega
            have h2 : gotA ⟨none, some iB⟩ m = false := by simp [gotA]
            rw [h1, h2, ihx (m + 1) (by omega)]; rfl
        exact hcongr bs (iA + 1) (by omega)
      rw [hrest, listWelfareAux_single_B iB bs (iA + 1) (by omega) (by simp at hB2; omega)]
      have hsubB : iB - iA = (iB - (iA + 1)) + 1 := by omega
      simp [hsubB]
    · by_cases heqB : iB = k
      · subst heqB
        have hA : gotA ⟨some iA, some iB⟩ iB = false := by unfold gotA; simp [hne]
        have hB : gotB ⟨some iA, some iB⟩ iB = true := by simp [gotB]
        rw [hA, hB]
        have hrest : listWelfareAux ⟨some iA, some iB⟩ bs (iB + 1) = listWelfareAux ⟨some iA, none⟩ bs (iB + 1) := by
          have hcongr : ∀ l m, m > iB → listWelfareAux ⟨some iA, some iB⟩ l m = listWelfareAux ⟨some iA, none⟩ l m := by
            intro l
            induction l with
            | nil => intros; rfl
            | cons x xs ihx =>
              intro m hm
              unfold listWelfareAux
              have h1 : gotB ⟨some iA, some iB⟩ m = false := by
                unfold gotB
                cases h : (some iB == some m) with
                | false => rfl
                | true => have := Option.some.inj (beq_iff_eq.mp h); omega
              have h2 : gotB ⟨some iA, none⟩ m = false := by simp [gotB]
              rw [h1, h2, ihx (m + 1) (by omega)]; rfl
          exact hcongr bs (iB + 1) (by omega)
        rw [hrest, listWelfareAux_single_A iA bs (iB + 1) (by omega) (by simp at hA2; omega)]
        have hsubA : iA - iB = (iA - (iB + 1)) + 1 := by omega
        simp [hsubA]; omega
      · have hA : gotA ⟨some iA, some iB⟩ k = false := by unfold gotA; simp [heqA]
        have hB : gotB ⟨some iA, some iB⟩ k = false := by unfold gotB; simp [heqB]
        have hv0 : valOfFull b false false = 0 := by unfold valOfFull toBid valOf; cases b.2.1 <;> rfl
        rw [hA, hB, hv0]
        have hrest := ih (k + 1) (by omega) (by simp at hA2; omega) (by omega) (by simp at hB2; omega)
        have hsubA : iA - k = (iA - (k + 1)) + 1 := by omega
        have hsubB : iB - k = (iB - (k + 1)) + 1 := by omega
        simp [hrest, hsubA, hsubB]

-- Helper for `getD` on `(bs.zipIdx).map f`
theorem getD_map_zipIdx (bs : List Bid) (f : Bid × Nat → Nat) (i k : Nat) (hi : i < bs.length) :
    ((bs.zipIdx k).map f).getD i 0 = f (bs[i], k + i) := by
  induction bs generalizing i k with
  | nil => simp at hi
  | cons b bs ih =>
    cases i with
    | zero => simp
    | succ i' =>
      simp only [List.zipIdx_cons, List.map_cons, List.getD_cons_succ, List.getElem_cons_succ]
      rw [ih i' (k + 1) (by simp at hi; omega)]
      have : k + 1 + i' = k + (i' + 1) := by omega
      rw [this]

-- Helper for `sumPays` when `pay` is non-negative and singles out indices
theorem sumPays_ge_one {V D : Nat} (M : FullMechanism V D) (bids : List FullBid)
    (hnn : ∀ j, M.pay bids j ≥ 0) (start len idx : Nat) (h1 : start ≤ idx) (h2 : idx < start + len) :
    sumPays M bids start len ≥ M.pay bids idx := by
  induction len generalizing start with
  | zero => omega
  | succ len' ih =>
    unfold sumPays
    by_cases heq : idx = start
    · subst heq
      have hrest_nn : ∀ s l, sumPays M bids s l ≥ 0 := by
        intro s l
        induction l generalizing s with
        | zero => unfold sumPays; omega
        | succ l' ihl => unfold sumPays; have := hnn s; have := ihl (s + 1); omega
      have := hrest_nn (idx + 1) len'
      omega
    · have hrec := ih (start + 1) (by omega) (by omega)
      have := hnn start
      omega

theorem sumPays_ge_two {V D : Nat} (M : FullMechanism V D) (bids : List FullBid)
    (hnn : ∀ j, M.pay bids j ≥ 0) (start len i1 i2 : Nat) (hne : i1 ≠ i2)
    (h1a : start ≤ i1) (h1b : i1 < start + len) (h2a : start ≤ i2) (h2b : i2 < start + len) :
    sumPays M bids start len ≥ M.pay bids i1 + M.pay bids i2 := by
  induction len generalizing start with
  | zero => omega
  | succ len' ih =>
    unfold sumPays
    by_cases h1 : i1 = start
    · subst h1
      have h2 := sumPays_ge_one M bids hnn (i1 + 1) len' i2 (by omega) (by omega)
      omega
    · by_cases h2 : i2 = start
      · subst h2
        have h1' := sumPays_ge_one M bids hnn (i2 + 1) len' i1 (by omega) (by omega)
        omega
      · have hrec := ih (start + 1) (by omega) (by omega) (by omega) (by omega)
        have := hnn start
        omega

-- ---- 7C. `maxKind` & `maxKindExcept` under `eraseIdx` and `++` ----

theorem maxKind_append (knd : Bundle) (l1 l2 : List Bid) :
    maxKind knd (l1 ++ l2) = max (maxKind knd l1) (maxKind knd l2) := by
  induction l1 with
  | nil => simp [maxKind]
  | cons b bs ih => simp [maxKind, ih, Nat.max_assoc]

theorem maxKindExcept_append_ge_left (knd : Bundle) (skip : Nat) (l1 l2 : List Bid) (k : Nat)
    (hskip : skip ≥ k + l1.length) :
    maxKindExcept knd skip (l1 ++ l2) k ≥ maxKind knd l1 := by
  induction l1 generalizing k with
  | nil => simp [maxKind]
  | cons b bs ih =>
    simp only [List.cons_append, maxKindExcept, maxKind]
    have hne : k ≠ skip := by simp at hskip; omega
    simp [hne]
    have hrec := ih (k + 1) (by simp at hskip; omega)
    omega

theorem maxKindExcept_eq_maxKind_eraseIdx (knd : Bundle) (bs : List Bid) (i k : Nat) :
    maxKindExcept knd (k + i) bs k = maxKind knd (bs.eraseIdx i) := by
  induction bs generalizing i k with
  | nil => simp [maxKindExcept, maxKind]
  | cons b bs ih =>
    cases i with
    | zero =>
      simp only [Nat.add_zero, maxKindExcept, ne_eq, not_true_eq_false, false_and, ↓reduceIte,
                 Nat.zero_max, List.eraseIdx_cons_zero]
      have hbig : ∀ l m, m > k → maxKindExcept knd k l m = maxKind knd l := by
        intro l
        induction l with
        | nil => intros; rfl
        | cons x xs ihx =>
          intro m hm
          simp only [maxKindExcept, maxKind]
          have hne : m ≠ k := by omega
          simp [hne, ihx (m + 1) (by omega)]
      exact hbig bs (k + 1) (by omega)
    | succ i' =>
      simp only [maxKindExcept, List.eraseIdx_cons_succ, maxKind]
      have hif : (if k ≠ k + (i' + 1) ∧ b.kind == knd then b.val else 0) =
                 (if b.kind == knd then b.val else 0) := by simp
      rw [hif]
      have hadd : k + (i' + 1) = (k + 1) + i' := by omega
      rw [hadd, ih i' (k + 1)]

theorem maxKind_le_V (knd : Bundle) (V : Nat) (bids : List FullBid) (hval : validProfile V bids) :
    maxKind knd (toBids bids) ≤ V := by
  induction bids with
  | nil => simp [toBids, maxKind]
  | cons b bs ih =>
    have hb : 1 ≤ b.2.2 ∧ b.2.2 ≤ V := hval b (List.mem_cons_self ..)
    have hbs : validProfile V bs := fun x hx => hval x (List.mem_cons_of_mem _ hx)
    have hrec := ih hbs
    unfold toBids at hrec ⊢
    simp only [List.map_cons, maxKind, toBid]
    by_cases hk : (b.2.1 == knd) = true
    · simp only [hk, ↓reduceIte]; omega
    · simp only [hk, Bool.false_eq_true, ↓reduceIte]; omega

theorem toBids_pos (V : Nat) (bids : List FullBid) (hval : validProfile V bids) :
    ∀ b ∈ toBids bids, b.val ≥ 1 := by
  intro b hb
  simp only [toBids, List.mem_map] at hb
  rcases hb with ⟨fb, hfb, rfl⟩
  exact (hval fb hfb).1

theorem validProfile_eraseIdx {V : Nat} {bids : List FullBid} (hval : validProfile V bids) (i : Nat) :
    validProfile V (bids.eraseIdx i) := by
  intro b hb
  exact hval b (List.mem_of_mem_eraseIdx hb)

theorem validProfile_append {V : Nat} {l1 l2 : List FullBid} (h1 : validProfile V l1) (h2 : validProfile V l2) :
    validProfile V (l1 ++ l2) := by
  intro b hb
  rcases List.mem_append.mp hb with h | h
  · exact h1 b h
  · exact h2 b h

theorem validProfile_set {V : Nat} {bids : List FullBid} (hval : validProfile V bids) (i : Nat)
    (b' : FullBid) (hb' : validFullBid V b') : validProfile V (bids.set i b') := by
  intro x hx
  rcases List.mem_iff_getElem.mp hx with ⟨j, hj, rfl⟩
  by_cases hij : j = i
  · subst hij; rw [List.getElem_set_self]; exact hb'
  · rw [List.getElem_set_ne (Ne.symm hij)]
    exact hval _ (List.getElem_mem (by simp at hj; exact hj))

-- ---- 7D. `mechPinchFull`: NPT, IR, Exact Efficiency + Tightness ----

theorem mechPinchFull_npt (V : Nat) : IsNPT (mechPinchFull V) := by
  intro bids _ i _; unfold mechPinchFull; dsimp only; exact Int.natCast_nonneg _

theorem mechPinchFull_pay_nonneg (V : Nat) (bids : List FullBid) (j : Nat) :
    (mechPinchFull V).pay bids j ≥ 0 := by
  unfold mechPinchFull; dsimp only; exact Int.natCast_nonneg _

theorem mechPinchFull_ir (V : Nat) (hV : V ≥ 3) : IsIR (mechPinchFull V) := by
  intro bids hval i hi
  have hpos := toBids_pos V bids hval
  have hlen : (toBids bids).length = bids.length := List.length_map ..
  have hspA := top2Kind_spec Bundle.A (toBids bids) hpos
  have hspB := top2Kind_spec Bundle.B (toBids bids) hpos
  have hspAB := top2Kind_spec Bundle.AB (toBids bids) hpos
  unfold mechPinchFull; dsimp only; unfold mechPinch
  generalize hA_eq : top2Kind Bundle.A (toBids bids) = tA
  rcases tA with ⟨a1, ia, a2⟩
  generalize hB_eq : top2Kind Bundle.B (toBids bids) = tB
  rcases tB with ⟨b1, ib, b2⟩
  generalize hAB_eq : top2Kind Bundle.AB (toBids bids) = tAB
  rcases tAB with ⟨ab1, iab, ab2⟩
  rw [hA_eq] at hspA; rw [hB_eq] at hspB; rw [hAB_eq] at hspAB
  dsimp only at hspA hspB hspAB ⊢
  simp only [Int.ofNat_one, Int.mul_one]
  by_cases hsp : canSplit V a1 b1 ab1 = true
  · simp only [hsp, ↓reduceIte]
    rw [getD_map_zipIdx _ _ i 0 (by omega)]
    dsimp only; rw [Nat.zero_add]
    by_cases hia : (some i == ia) = true
    · rw [hia]; simp only [↓reduceIte]
      have hia_eq : ia = some i := (beq_iff_eq.mp hia).symm
      rcases hspA.2.2.2.1 i hia_eq with ⟨_, hkind, hval_i, _⟩
      have hgotA : gotA ⟨ia, ib⟩ i = true := by simp [gotA, hia_eq]
      have hvi : valOfFull bids[i] (gotA ⟨ia, ib⟩ i) (gotB ⟨ia, ib⟩ i) = a1 := by
        unfold valOfFull valOf; simp only [toBids, List.getElem_map] at hkind hval_i
        rw [hkind, hgotA]; simp only [↓reduceIte, hval_i]
      rw [hvi]
      have hle := split_payment_le_val hspA.1 hsp
      omega
    · by_cases hib : (some i == ib) = true
      · simp only [hia, Bool.false_eq_true, hib, ↓reduceIte]
        have hib_eq : ib = some i := (beq_iff_eq.mp hib).symm
        rcases hspB.2.2.2.1 i hib_eq with ⟨_, hkind, hval_i, _⟩
        have hgotB : gotB ⟨ia, ib⟩ i = true := by simp [gotB, hib_eq]
        have hvi : valOfFull bids[i] (gotA ⟨ia, ib⟩ i) (gotB ⟨ia, ib⟩ i) = b1 := by
          unfold valOfFull valOf; simp only [toBids, List.getElem_map] at hkind hval_i
          rw [hkind, hgotB]; simp only [↓reduceIte, hval_i]
        rw [hvi]
        have hsp_sym : canSplit V b1 a1 ab1 = true := by
          unfold canSplit at hsp ⊢; simp only [decide_eq_true_eq] at hsp ⊢; omega
        have hle := split_payment_le_val hspB.1 hsp_sym
        omega
      · simp only [hia, hib, Bool.false_eq_true, ↓reduceIte]; omega
  · simp only [hsp, Bool.false_eq_true, ↓reduceIte]
    by_cases hz : a1 = 0 ∧ b1 = 0 ∧ ab1 = 0
    · simp only [hz, and_self, ↓reduceIte]
      have : ((toBids bids).map (fun _ => 0)).getD i 0 = 0 := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem (by omega)]; rfl
      rw [this]; omega
    · simp only [hz, ↓reduceIte]
      by_cases hAwin : a1 ≥ b1 ∧ a1 ≥ ab1
      · simp only [hAwin, and_self, ↓reduceIte]
        rw [getD_map_zipIdx _ _ i 0 (by omega)]
        dsimp only; rw [Nat.zero_add]
        by_cases hia : (some i == ia) = true
        · rw [hia]; simp only [↓reduceIte]
          have hia_eq : ia = some i := (beq_iff_eq.mp hia).symm
          rcases hspA.2.2.2.1 i hia_eq with ⟨_, hkind, hval_i, _⟩
          have hgotA : gotA ⟨ia, none⟩ i = true := by simp [gotA, hia_eq]
          have hvi : valOfFull bids[i] (gotA ⟨ia, none⟩ i) (gotB ⟨ia, none⟩ i) = a1 := by
            unfold valOfFull valOf; simp only [toBids, List.getElem_map] at hkind hval_i
            rw [hkind, hgotA]; simp only [↓reduceIte, hval_i]
          rw [hvi]; omega
        · simp only [hia, Bool.false_eq_true, ↓reduceIte]; omega
      · simp only [hAwin, ↓reduceIte]
        by_cases hBwin : b1 ≥ a1 ∧ b1 ≥ ab1
        · simp only [hBwin, and_self, ↓reduceIte]
          rw [getD_map_zipIdx _ _ i 0 (by omega)]
          dsimp only; rw [Nat.zero_add]
          by_cases hib : (some i == ib) = true
          · rw [hib]; simp only [↓reduceIte]
            have hib_eq : ib = some i := (beq_iff_eq.mp hib).symm
            rcases hspB.2.2.2.1 i hib_eq with ⟨_, hkind, hval_i, _⟩
            have hgotB : gotB ⟨none, ib⟩ i = true := by simp [gotB, hib_eq]
            have hvi : valOfFull bids[i] (gotA ⟨none, ib⟩ i) (gotB ⟨none, ib⟩ i) = b1 := by
              unfold valOfFull valOf; simp only [toBids, List.getElem_map] at hkind hval_i
              rw [hkind, hgotB]; simp only [↓reduceIte, hval_i]
            rw [hvi]; omega
          · simp only [hib, Bool.false_eq_true, ↓reduceIte]; omega
        · simp only [hBwin, ↓reduceIte]
          rw [getD_map_zipIdx _ _ i 0 (by omega)]
          dsimp only; rw [Nat.zero_add]
          by_cases hiab : (some i == iab) = true
          · rw [hiab]; simp only [↓reduceIte]
            have hiab_eq : iab = some i := (beq_iff_eq.mp hiab).symm
            rcases hspAB.2.2.2.1 i hiab_eq with ⟨_, hkind, hval_i, _⟩
            have hgotA : gotA ⟨iab, iab⟩ i = true := by simp [gotA, hiab_eq]
            have hgotB : gotB ⟨iab, iab⟩ i = true := by simp [gotB, hiab_eq]
            have hvi : valOfFull bids[i] (gotA ⟨iab, iab⟩ i) (gotB ⟨iab, iab⟩ i) = ab1 := by
              unfold valOfFull valOf; simp only [toBids, List.getElem_map] at hkind hval_i
              rw [hkind, hgotA, hgotB]; simp [hval_i]
            rw [hvi]
            have hnsp : canSplit V a1 b1 ab1 = false := by
              cases h : canSplit V a1 b1 ab1
              · rfl
              · exact absurd h hsp
            have hle := ab_payment_le_val hV hspAB.1 (by omega) (by omega) hnsp
            omega
          · simp only [hiab, Bool.false_eq_true, ↓reduceIte]; omega

theorem mechPinchFull_welfare_eq_summary (V : Nat) (bids : List FullBid) (hval : validProfile V bids) :
    totalWelfare (mechPinchFull V) bids =
      pinchWelfareSummary V (maxKind Bundle.A (toBids bids))
                            (maxKind Bundle.B (toBids bids))
                            (maxKind Bundle.AB (toBids bids)) := by
  have hpos := toBids_pos V bids hval
  have hspA := top2Kind_spec Bundle.A (toBids bids) hpos
  have hspB := top2Kind_spec Bundle.B (toBids bids) hpos
  have hspAB := top2Kind_spec Bundle.AB (toBids bids) hpos
  unfold totalWelfare mechPinchFull mechPinch pinchWelfareSummary
  generalize hA_eq : top2Kind Bundle.A (toBids bids) = tA
  rcases tA with ⟨a1, ia, a2⟩
  generalize hB_eq : top2Kind Bundle.B (toBids bids) = tB
  rcases tB with ⟨b1, ib, b2⟩
  generalize hAB_eq : top2Kind Bundle.AB (toBids bids) = tAB
  rcases tAB with ⟨ab1, iab, ab2⟩
  rw [hA_eq] at hspA; rw [hB_eq] at hspB; rw [hAB_eq] at hspAB
  dsimp only at hspA hspB hspAB ⊢
  rw [← hspA.2.2.1, ← hspB.2.2.1, ← hspAB.2.2.1]
  rw [hA_eq, hB_eq, hAB_eq]; dsimp only
  by_cases hsp : canSplit V a1 b1 ab1 = true
  · simp only [hsp, ↓reduceIte]
    have ha1_pos : a1 > 0 := by unfold canSplit at hsp; simp at hsp; omega
    have hb1_pos : b1 > 0 := by unfold canSplit at hsp; simp at hsp; omega
    cases hia : ia with
    | none => have := hspA.2.1.mpr hia; omega
    | some jA =>
      cases hib : ib with
      | none => have := hspB.2.1.mpr hib; omega
      | some jB =>
        rcases hspA.2.2.2.1 jA hia with ⟨hjA, hkA, hvA, _⟩
        rcases hspB.2.2.2.1 jB hib with ⟨hjB, hkB, hvB, _⟩
        have hne : jA ≠ jB := by
          intro heq; subst heq; rw [hkA] at hkB; cases hkB
        simp only [toBids, List.length_map, List.getElem_map] at hjA hjB hkA hkB hvA hvB
        rw [listWelfareAux_split jA jB hne bids 0 (Nat.zero_le _) (by omega) (Nat.zero_le _) (by omega)]
        simp only [Nat.sub_zero, valOfFull, valOf, hkA, hkB, ↓reduceIte, hvA, hvB]
  · simp only [hsp, Bool.false_eq_true, ↓reduceIte]
    by_cases hz : a1 = 0 ∧ b1 = 0 ∧ ab1 = 0
    · rcases hz with ⟨rfl, rfl, rfl⟩
      simp only [and_self, ↓reduceIte, Nat.max_self]
      exact listWelfareAux_eq_ite ⟨none, none⟩ bids 0 (fun _ h => by cases h) (fun _ h => by cases h)
    · simp only [hz, ↓reduceIte]
      by_cases hAwin : a1 ≥ b1 ∧ a1 ≥ ab1
      · simp only [hAwin, and_self, ↓reduceIte]
        have ha1_pos : a1 > 0 := by omega
        cases hia : ia with
        | none => have := hspA.2.1.mpr hia; omega
        | some jA =>
          rcases hspA.2.2.2.1 jA hia with ⟨hjA, hkA, hvA, _⟩
          simp only [toBids, List.length_map, List.getElem_map] at hjA hkA hvA
          rw [listWelfareAux_single_A jA bids 0 (Nat.zero_le _) (by omega)]
          simp only [Nat.sub_zero, valOfFull, valOf, hkA, ↓reduceIte, hvA]; omega
      · simp only [hAwin, ↓reduceIte]
        by_cases hBwin : b1 ≥ a1 ∧ b1 ≥ ab1
        · simp only [hBwin, and_self, ↓reduceIte]
          have hb1_pos : b1 > 0 := by omega
          cases hib : ib with
          | none => have := hspB.2.1.mpr hib; omega
          | some jB =>
            rcases hspB.2.2.2.1 jB hib with ⟨hjB, hkB, hvB, _⟩
            simp only [toBids, List.length_map, List.getElem_map] at hjB hkB hvB
            rw [listWelfareAux_single_B jB bids 0 (Nat.zero_le _) (by omega)]
            simp only [Nat.sub_zero, valOfFull, valOf, hkB, ↓reduceIte, hvB]; omega
        · simp only [hBwin, ↓reduceIte]
          have hab1_pos : ab1 > 0 := by omega
          cases hiab : iab with
          | none => have := hspAB.2.1.mpr hiab; omega
          | some jAB =>
            rcases hspAB.2.2.2.1 jAB hiab with ⟨hjAB, hkAB, hvAB, _⟩
            simp only [toBids, List.length_map, List.getElem_map] at hjAB hkAB hvAB
            rw [listWelfareAux_single_AB jAB bids 0 (Nat.zero_le _) (by omega)]
            simp only [Nat.sub_zero, valOfFull, valOf, hkAB, Bool.and_self, ↓reduceIte, hvAB]; omega

theorem mechPinchFull_efficiency (V : Nat) (hV : V ≥ 3) (bids : List FullBid) (hval : validProfile V bids) :
    totalWelfare (mechPinchFull V) bids * (3 * kOf V + 1) ≥ optWelfare bids * (2 * kOf V + 1) := by
  rw [mechPinchFull_welfare_eq_summary V bids hval]
  unfold optWelfare
  exact mechPinch_efficiency_forall_V_forall_n V _ _ _ hV

/-- Explicit valid tightness witness attaining exact `(2k+1)/(3k+1)` for every `V >= 3`. -/
theorem mechPinchFull_tight_witness (V : Nat) (hV : V ≥ 3) :
    let m := mOf V
    let k := kOf V
    let W : List FullBid := [(0, Bundle.AB, m), (1, Bundle.B, k), (2, Bundle.A, m)]
    validProfile V W ∧ optWelfare W > 0 ∧
    totalWelfare (mechPinchFull V) W * (3 * k + 1) = optWelfare W * (2 * k + 1) := by
  intro m k W
  have hk : k ≥ 1 := kOf_pos hV
  have hm_le : m ≤ V := mOf_le_V hV
  have hk_le : k ≤ V := by unfold k kOf; omega
  have hm_pos : 1 ≤ m := by unfold m mOf; omega
  have hval : validProfile V W :=
    validProfile_cons ⟨hm_pos, hm_le⟩ (validProfile_cons ⟨hk, hk_le⟩ (validProfile_cons ⟨hm_pos, hm_le⟩ validProfile_nil))
  have hopt : optWelfare W = 3 * k + 1 := by
    simp [optWelfare, toBids, toBid, maxKind, W]; unfold m mOf; omega
  have hwf : totalWelfare (mechPinchFull V) W = 2 * k + 1 := by
    rw [mechPinchFull_welfare_eq_summary V W hval]
    have hA : maxKind Bundle.A (toBids W) = m := by simp [toBids, toBid, maxKind, W]
    have hB : maxKind Bundle.B (toBids W) = k := by simp [toBids, toBid, maxKind, W]
    have hAB : maxKind Bundle.AB (toBids W) = m := by simp [toBids, toBid, maxKind, W]
    rw [hA, hB, hAB]
    have hnsp : ¬(m > 0 ∧ k > 0 ∧ mOf V * k > kOf V * m ∧ mOf V * m > kOf V * m ∧ m + k > m) := by
      intro ⟨_, _, hmk, _, _⟩
      have : mOf V * k = kOf V * m := by exact Nat.mul_comm (mOf V) (kOf V)
      omega
    have hnsp_b : canSplit V m k m = false := by
      unfold canSplit; exact decide_eq_false hnsp
    unfold pinchWelfareSummary
    rw [hnsp_b]; simp only [Bool.false_eq_true, ↓reduceIte]; unfold m mOf; omega
  refine ⟨hval, by omega, ?_⟩
  rw [hwf, hopt]; exact Nat.mul_comm _ _

-- ---- 7E. Universal `1 -> s` FNP (and DSIC as `s = 1`!) for `mechPinchFull V` ----

/-- Exact characterization of bidder `i`'s truthful utility in `mechPinchFull V`:
    always `>= v - tau(kind, rival_maxes)` (and `>= 0` by IR)! -/
theorem mechPinchFull_truthful_util_ge (V : Nat) (hV : V ≥ 3) (bids : List FullBid)
    (hval : validProfile V bids) (i : Nat) (hi : i < bids.length) :
    let R := toBids (bids.eraseIdx i)
    let aO := maxKind Bundle.A R
    let bO := maxKind Bundle.B R
    let abO := maxKind Bundle.AB R
    let tb := bids[i]
    agentUtil (mechPinchFull V) bids i tb ≥ 0 ∧
    (tb.2.1 = Bundle.A → agentUtil (mechPinchFull V) bids i tb ≥ (tb.2.2 : Int) - (tauA V aO bO abO : Int)) ∧
    (tb.2.1 = Bundle.B → agentUtil (mechPinchFull V) bids i tb ≥ (tb.2.2 : Int) - (tauB V aO bO abO : Int)) ∧
    (tb.2.1 = Bundle.AB → agentUtil (mechPinchFull V) bids i tb ≥ (tb.2.2 : Int) - (tauAB V aO bO abO : Int)) := by
  intro R aO bO abO tb
  have hir0 := mechPinchFull_ir V hV bids hval i hi
  have hu0 : agentUtil (mechPinchFull V) bids i tb ≥ 0 := by
    unfold agentUtil; dsimp only [tb]
    simp only [Int.ofNat_one, Int.mul_one] at hir0 ⊢; omega
  have hpos := toBids_pos V bids hval
  have htb_pos : tb.2.2 ≥ 1 := (hval tb (List.getElem_mem hi)).1
  have hlen : (toBids bids).length = bids.length := List.length_map ..
  have hR_eq : R = (toBids bids).eraseIdx i := by
    unfold R toBids; exact map_eraseIdx toBid bids i
  have haO_ex : aO = maxKindExcept Bundle.A i (toBids bids) 0 := by
    unfold aO; rw [hR_eq, ← maxKindExcept_eq_maxKind_eraseIdx Bundle.A (toBids bids) i 0, Nat.zero_add]
  have hbO_ex : bO = maxKindExcept Bundle.B i (toBids bids) 0 := by
    unfold bO; rw [hR_eq, ← maxKindExcept_eq_maxKind_eraseIdx Bundle.B (toBids bids) i 0, Nat.zero_add]
  have habO_ex : abO = maxKindExcept Bundle.AB i (toBids bids) 0 := by
    unfold abO; rw [hR_eq, ← maxKindExcept_eq_maxKind_eraseIdx Bundle.AB (toBids bids) i 0, Nat.zero_add]
  have hspA := top2Kind_spec Bundle.A (toBids bids) hpos
  have hspB := top2Kind_spec Bundle.B (toBids bids) hpos
  have hspAB := top2Kind_spec Bundle.AB (toBids bids) hpos
  -- Auxiliary: if bids[i].kind ≠ knd then maxKind knd (toBids bids) = maxKindExcept knd i (toBids bids) 0
  have hmax_other_kind : ∀ knd, tb.2.1 ≠ knd → maxKind knd (toBids bids) = maxKindExcept knd i (toBids bids) 0 := by
    intro knd hne
    have haux : ∀ (bs : List Bid) (j k : Nat) (hj : j < bs.length), bs[j].kind ≠ knd →
        maxKind knd bs = maxKindExcept knd (k + j) bs k := by
      intro bs
      induction bs with
      | nil => intro _ _ h _; simp at h
      | cons x xs ih =>
        intro j k hj hxk
        cases j with
        | zero =>
          simp only [List.getElem_cons_zero] at hxk
          have hbf : (x.kind == knd) = false := by simp [hxk]
          simp only [maxKind, maxKindExcept, Nat.add_zero, hbf, ↓reduceIte, ne_eq, not_true_eq_false, false_and, Nat.zero_max]
          have hbig : ∀ l m, m > k → maxKind knd l = maxKindExcept knd k l m := by
            intro l; induction l with
            | nil => intros; rfl
            | cons y ys ihy => intro m hm; simp [maxKind, maxKindExcept, show m ≠ k by omega, ihy (m + 1) (by omega)]
          exact hbig xs (k + 1) (by omega)
        | succ j' =>
          simp only [List.getElem_cons_succ] at hxk
          simp only [maxKind, maxKindExcept]
          have hne : k ≠ k + (j' + 1) := by omega
          have hif : (if k ≠ k + (j' + 1) ∧ x.kind == knd then x.val else 0) =
                     (if x.kind == knd then x.val else 0) := by simp
          rw [hif]
          have hadd : k + (j' + 1) = (k + 1) + j' := by omega
          rw [hadd, ih j' (k + 1) (by simp at hj; omega) hxk]
    have := haux (toBids bids) i 0 (by omega) (by simp [toBids, toBid]; exact hne)
    simpa only [Nat.zero_add] using this
  -- Auxiliary: if bids[i].kind = knd and tb.2.2 > maxKindExcept knd i (toBids bids) 0, then top2Kind picks (tb.2.2, some i, maxKindExcept)!
  have hstrict_win : ∀ knd, tb.2.1 = knd → tb.2.2 > maxKindExcept knd i (toBids bids) 0 →
      (top2Kind knd (toBids bids)).1 = tb.2.2 ∧
      (top2Kind knd (toBids bids)).2.1 = some i ∧
      (top2Kind knd (toBids bids)).2.2 = maxKindExcept knd i (toBids bids) 0 := by
    intro knd hkd hgt
    have hsp := top2Kind_spec knd (toBids bids) hpos
    generalize ht : top2Kind knd (toBids bids) = t
    rcases t with ⟨v1, i1, v2⟩
    rw [ht] at hsp; dsimp only at hsp ⊢
    have hwin : i1 = some i := by
      by_cases h : i1 = some i
      · exact h
      · exfalso
        have hle := hsp.2.2.2.2 i (by omega) (by simp only [toBids, List.getElem_map, toBid]; exact hkd) h
        -- Also v2 ≤ v1; if i1 = some j (j ≠ i), then bs[j].val = v1 ≤ maxKindExcept!
        cases hi1 : i1 with
        | none =>
          have hv0 := hsp.2.1.mpr hi1
          have : v2 = 0 := by omega
          simp only [toBids, List.getElem_map, toBid] at hle; dsimp only [tb] at hgt; omega
        | some j =>
          have hjne : j ≠ i := fun heq => h (by rw [hi1, heq])
          rcases hsp.2.2.2.1 j hi1 with ⟨hj, hjk, hjv, _⟩
          have hjle : (toBids bids)[j].val ≤ maxKindExcept knd i (toBids bids) 0 := by
            have hmem_ex : ∀ (bs : List Bid) (skip k j0 : Nat) (hj0 : j0 < bs.length),
                k + j0 ≠ skip → bs[j0].kind = knd → bs[j0].val ≤ maxKindExcept knd skip bs k := by
              intro bs
              induction bs with
              | nil => intro _ _ _ h; simp at h
              | cons x xs ihx =>
                intro skip k j0 hj0 hne0 hxk
                cases j0 with
                | zero =>
                  simp only [Nat.add_zero] at hne0; simp only [List.getElem_cons_zero] at hxk ⊢
                  simp only [maxKindExcept, hne0, hxk, ne_eq, not_false_eq_true, beq_self_eq_true, and_self, ↓reduceIte]
                  exact Nat.le_max_left ..
                | succ j' =>
                  simp only [List.getElem_cons_succ] at hxk ⊢
                  simp only [maxKindExcept]
                  have hrec := ihx skip (k + 1) j' (by simp at hj0; omega) (by omega) hxk
                  omega
            exact hmem_ex (toBids bids) i 0 j hj (by omega) hjk
          simp only [toBids, List.getElem_map, toBid] at hle; dsimp only [tb] at hgt; omega
    rcases hsp.2.2.2.1 i hwin with ⟨_, _, hv1, hv2⟩
    simp only [toBids, List.getElem_map, toBid] at hv1
    exact ⟨hv1.symm, hwin, hv2⟩
  refine ⟨hu0, ?_, ?_, ?_⟩
  · -- True kind = A
    intro hkA
    by_cases hgt : tb.2.2 > tauA V aO bO abO
    · have haO_le : aO ≤ tauA V aO bO abO := by unfold tauA; split <;> omega
      have hsw := hstrict_win Bundle.A hkA (by omega)
      have hb1_eq : (top2Kind Bundle.B (toBids bids)).1 = bO := by
        rw [hspB.2.2.1, hmax_other_kind Bundle.B (by rw [hkA]; decide), ← hbO_ex]
      have hab1_eq : (top2Kind Bundle.AB (toBids bids)).1 = abO := by
        rw [hspAB.2.2.1, hmax_other_kind Bundle.AB (by rw [hkA]; decide), ← habO_ex]
      unfold agentUtil mechPinchFull mechPinch
      simp only [Int.ofNat_one, Int.mul_one]
      generalize hA_eq : top2Kind Bundle.A (toBids bids) = tA
      rcases tA with ⟨a1, ia, a2⟩
      generalize hB_eq : top2Kind Bundle.B (toBids bids) = tB
      rcases tB with ⟨b1, ib, b2⟩
      generalize hAB_eq : top2Kind Bundle.AB (toBids bids) = tAB
      rcases tAB with ⟨ab1, iab, ab2⟩
      rw [hA_eq] at hsw; rw [hB_eq] at hb1_eq; rw [hAB_eq] at hab1_eq
      dsimp only at hsw hb1_eq hab1_eq ⊢
      rcases hsw with ⟨rfl, rfl, rfl⟩
      rw [← haO_ex, hb1_eq, hab1_eq]
      by_cases hcond : bO > 0 ∧ mOf V * bO > kOf V * abO
      · have htau : tauA V aO bO abO = max aO (splitThresh V bO abO) := by unfold tauA; simp [hcond]
        have hsp_true : canSplit V tb.2.2 bO abO = true :=
          canSplit_of_ge_splitThresh htb_pos hcond.1 hcond.2 (by rw [htau] at hgt; omega)
        simp only [hsp_true, ↓reduceIte]
        rw [getD_map_zipIdx _ _ i 0 (by omega)]
        dsimp only; rw [Nat.zero_add, beq_self_eq_true]; simp only [↓reduceIte]
        have hgotA : gotA ⟨some i, ib⟩ i = true := by simp [gotA]
        have hvi : valOfFull tb (gotA ⟨some i, ib⟩ i) (gotB ⟨some i, ib⟩ i) = tb.2.2 := by
          unfold valOfFull toBid valOf; rw [hkA, hgotA]; simp only [↓reduceIte]
        rw [hvi, htau]; omega
      · have htau : tauA V aO bO abO = max aO (max bO abO) := by unfold tauA; simp [hcond]
        have hnsp : canSplit V tb.2.2 bO abO = false := by
          unfold canSplit; simp only [decide_eq_false_iff_not]; intro h; exact hcond ⟨h.2.1, h.2.2.1⟩
        have hAwin : tb.2.2 ≥ bO ∧ tb.2.2 ≥ abO := by rw [htau] at hgt; omega
        have hnz : ¬(tb.2.2 = 0 ∧ bO = 0 ∧ abO = 0) := by omega
        simp only [hnsp, Bool.false_eq_true, ↓reduceIte, hnz, hAwin, and_self]
        rw [getD_map_zipIdx _ _ i 0 (by omega)]
        dsimp only; rw [Nat.zero_add, beq_self_eq_true]; simp only [↓reduceIte]
        have hgotA : gotA ⟨some i, none⟩ i = true := by simp [gotA]
        have hvi : valOfFull tb (gotA ⟨some i, none⟩ i) (gotB ⟨some i, none⟩ i) = tb.2.2 := by
          unfold valOfFull toBid valOf; rw [hkA, hgotA]; simp only [↓reduceIte]
        rw [hvi, htau]; omega
    · omega
  · -- True kind = B (symmetric twin of A)
    intro hkB
    by_cases hgt : tb.2.2 > tauB V aO bO abO
    · have hbO_le : bO ≤ tauB V aO bO abO := by unfold tauB; split <;> omega
      have hsw := hstrict_win Bundle.B hkB (by omega)
      have ha1_eq : (top2Kind Bundle.A (toBids bids)).1 = aO := by
        rw [hspA.2.2.1, hmax_other_kind Bundle.A (by rw [hkB]; decide), ← haO_ex]
      have hab1_eq : (top2Kind Bundle.AB (toBids bids)).1 = abO := by
        rw [hspAB.2.2.1, hmax_other_kind Bundle.AB (by rw [hkB]; decide), ← habO_ex]
      unfold agentUtil mechPinchFull mechPinch
      simp only [Int.ofNat_one, Int.mul_one]
      generalize hA_eq : top2Kind Bundle.A (toBids bids) = tA
      rcases tA with ⟨a1, ia, a2⟩
      generalize hB_eq : top2Kind Bundle.B (toBids bids) = tB
      rcases tB with ⟨b1, ib, b2⟩
      generalize hAB_eq : top2Kind Bundle.AB (toBids bids) = tAB
      rcases tAB with ⟨ab1, iab, ab2⟩
      rw [hB_eq] at hsw; rw [hA_eq] at ha1_eq; rw [hAB_eq] at hab1_eq
      dsimp only at hsw ha1_eq hab1_eq ⊢
      rcases hsw with ⟨rfl, rfl, rfl⟩
      rw [← hbO_ex, ha1_eq, hab1_eq]
      by_cases hcond : aO > 0 ∧ mOf V * aO > kOf V * abO
      · have htau : tauB V aO bO abO = max bO (splitThresh V aO abO) := by unfold tauB; simp [hcond]
        have hsp_sym : canSplit V tb.2.2 aO abO = true :=
          canSplit_of_ge_splitThresh htb_pos hcond.1 hcond.2 (by rw [htau] at hgt; omega)
        have hsp_true : canSplit V aO tb.2.2 abO = true := by
          unfold canSplit at hsp_sym ⊢; simp only [decide_eq_true_eq] at hsp_sym ⊢; omega
        simp only [hsp_true, ↓reduceIte]
        rw [getD_map_zipIdx _ _ i 0 (by omega)]
        dsimp only; rw [Nat.zero_add]
        -- Note ia ≠ some i since bids[i].kind = B ≠ A!
        have hia_ne : (some i == ia) = false := by
          cases hia_c : ia with
          | none => rfl
          | some jA =>
            rw [hA_eq] at hspA; dsimp only at hspA
            rcases hspA.2.2.2.1 jA hia_c with ⟨_, hkindA, _, _⟩
            simp only [toBids, List.getElem_map, toBid] at hkindA
            have hne_i : i ≠ jA := by intro heq; subst heq; rw [hkB] at hkindA; cases hkindA
            simp [hne_i]
        rw [hia_ne, beq_self_eq_true]; simp only [Bool.false_eq_true, ↓reduceIte]
        have hgotB : gotB ⟨ia, some i⟩ i = true := by simp [gotB]
        have hvi : valOfFull tb (gotA ⟨ia, some i⟩ i) (gotB ⟨ia, some i⟩ i) = tb.2.2 := by
          unfold valOfFull toBid valOf; rw [hkB, hgotB]; simp only [↓reduceIte]
        rw [hvi, htau]; omega
      · have htau : tauB V aO bO abO = max bO (max aO abO) := by unfold tauB; simp [hcond]
        have hnsp : canSplit V aO tb.2.2 abO = false := by
          unfold canSplit; simp only [decide_eq_false_iff_not]; intro h; exact hcond ⟨h.1, h.2.2.2.1⟩
        have hBwin : tb.2.2 ≥ aO ∧ tb.2.2 ≥ abO := by rw [htau] at hgt; omega
        have hnotA : ¬(aO ≥ tb.2.2 ∧ aO ≥ abO) := by rw [htau] at hgt; omega
        have hnz : ¬(aO = 0 ∧ tb.2.2 = 0 ∧ abO = 0) := by omega
        simp only [hnsp, Bool.false_eq_true, ↓reduceIte, hnz, hnotA, hBwin, and_self]
        rw [getD_map_zipIdx _ _ i 0 (by omega)]
        dsimp only; rw [Nat.zero_add, beq_self_eq_true]; simp only [↓reduceIte]
        have hgotB : gotB ⟨none, some i⟩ i = true := by simp [gotB]
        have hvi : valOfFull tb (gotA ⟨none, some i⟩ i) (gotB ⟨none, some i⟩ i) = tb.2.2 := by
          unfold valOfFull toBid valOf; rw [hkB, hgotB]; simp only [↓reduceIte]
        rw [hvi, htau]; omega
    · omega
  · -- True kind = AB
    intro hkAB
    by_cases hgt : tb.2.2 > tauAB V aO bO abO
    · have habO_le : abO ≤ tauAB V aO bO abO := by unfold tauAB; omega
      have hsw := hstrict_win Bundle.AB hkAB (by omega)
      have ha1_eq : (top2Kind Bundle.A (toBids bids)).1 = aO := by
        rw [hspA.2.2.1, hmax_other_kind Bundle.A (by rw [hkAB]; decide), ← haO_ex]
      have hb1_eq : (top2Kind Bundle.B (toBids bids)).1 = bO := by
        rw [hspB.2.2.1, hmax_other_kind Bundle.B (by rw [hkAB]; decide), ← hbO_ex]
      unfold agentUtil mechPinchFull mechPinch
      simp only [Int.ofNat_one, Int.mul_one]
      generalize hA_eq : top2Kind Bundle.A (toBids bids) = tA
      rcases tA with ⟨a1, ia, a2⟩
      generalize hB_eq : top2Kind Bundle.B (toBids bids) = tB
      rcases tB with ⟨b1, ib, b2⟩
      generalize hAB_eq : top2Kind Bundle.AB (toBids bids) = tAB
      rcases tAB with ⟨ab1, iab, ab2⟩
      rw [hAB_eq] at hsw; rw [hA_eq] at ha1_eq; rw [hB_eq] at hb1_eq
      dsimp only at hsw ha1_eq hb1_eq ⊢
      rcases hsw with ⟨rfl, rfl, rfl⟩
      rw [← habO_ex, ha1_eq, hb1_eq]
      have hsb_le : splitBlock V aO bO ≤ tauAB V aO bO abO := by unfold tauAB; omega
      have hnsp : canSplit V aO bO tb.2.2 = false :=
        not_canSplit_of_ge_splitBlock hV (by omega)
      have hnotA : ¬(aO ≥ bO ∧ aO ≥ tb.2.2) := by unfold tauAB at hgt; omega
      have hnotB : ¬(bO ≥ aO ∧ bO ≥ tb.2.2) := by unfold tauAB at hgt; omega
      have hnz : ¬(aO = 0 ∧ bO = 0 ∧ tb.2.2 = 0) := by omega
      simp only [hnsp, Bool.false_eq_true, ↓reduceIte, hnz, hnotA, hnotB]
      rw [getD_map_zipIdx _ _ i 0 (by omega)]
      dsimp only; rw [Nat.zero_add, beq_self_eq_true]; simp only [↓reduceIte]
      have hgotA : gotA ⟨some i, some i⟩ i = true := by simp [gotA]
      have hgotB : gotB ⟨some i, some i⟩ i = true := by simp [gotB]
      have hvi : valOfFull tb (gotA ⟨some i, some i⟩ i) (gotB ⟨some i, some i⟩ i) = tb.2.2 := by
        unfold valOfFull toBid valOf; rw [hkAB, hgotA, hgotB]; simp
      rw [hvi]; omega
    · omega

/-- Symmetric B-bidder version of `fnp_A_bidder_all_splits`. -/
theorem fnp_B_bidder_all_splits (V aO bO abO aAll bAll abAll : Nat)
    (hV : V ≥ 3) (habO_le : abO ≤ V)
    (ha : aAll ≥ aO) (hb : bAll ≥ bO) (hab : abAll ≥ abO) :
    (max bO (max aAll abAll) ≥ tauB V aO bO abO) ∧
    (tauAB V aAll bAll abO ≥ tauB V aO bO abO) ∧
    (aO > 0 → mOf V * aO > kOf V * abAll →
      max bO (splitThresh V aO abAll) ≥ tauB V aO bO abO) ∧
    (max aO (splitThresh V bAll abAll) + max bO (splitThresh V aAll abAll) ≥ tauB V aO bO abO) := by
  have hA := fnp_A_bidder_all_splits V bO aO abO bAll aAll abAll hV habO_le hb ha hab
  have htau_sym : tauB V aO bO abO = tauA V bO aO abO := rfl
  have htab_sym : tauAB V aAll bAll abO = tauAB V bAll aAll abO := by
    unfold tauAB splitBlock
    have h1 : (aAll > 0 ∧ bAll > 0) ↔ (bAll > 0 ∧ aAll > 0) := and_comm
    have h2 : aAll + bAll = bAll + aAll := Nat.add_comm ..
    have h3 : min aAll bAll = min bAll aAll := Nat.min_comm ..
    have h4 : max aAll bAll = max bAll aAll := Nat.max_comm ..
    by_cases hp : aAll > 0 ∧ bAll > 0
    · have hp' : bAll > 0 ∧ aAll > 0 := ⟨hp.2, hp.1⟩
      simp [hp, h2, h3, h4]
    · have hp' : ¬(bAll > 0 ∧ aAll > 0) := fun h => hp ⟨h.2, h.1⟩
      simp [hp, hp', h4]
  rw [htau_sym, htab_sym]
  exact ⟨hA.1, hA.2.1, hA.2.2.1, by have := hA.2.2.2; omega⟩

/-- Universal `1 -> s` False-Name-Proofness of `mechPinchFull V` for ALL `V >= 3`, ALL `n >= 1`, ALL `s >= 1`! -/
theorem mechPinchFull_fnp (V : Nat) (hV : V ≥ 3) : IsFNP (mechPinchFull V) := by
  intro bids hval i hi fakes hfne hvalF
  dsimp only
  let Rfull := bids.eraseIdx i
  let bids' := Rfull ++ fakes
  let start := Rfull.length
  let R := toBids Rfull
  let bs' := toBids bids'
  let aO := maxKind Bundle.A R
  let bO := maxKind Bundle.B R
  let abO := maxKind Bundle.AB R
  let tb := bids[i]
  change agentUtil (mechPinchFull V) bids i tb ≥
    (valOfFull tb (anyGotA ((mechPinchFull V).alloc bids') start fakes.length)
                  (anyGotB ((mechPinchFull V).alloc bids') start fakes.length) : Int) * (1 : Nat)
    - sumPays (mechPinchFull V) bids' start fakes.length
  simp only [Int.ofNat_one, Int.mul_one]
  have hvalR : validProfile V Rfull := validProfile_eraseIdx hval i
  have hval' : validProfile V bids' := validProfile_append hvalR hvalF
  have habO_le : abO ≤ V := maxKind_le_V Bundle.AB V Rfull hvalR
  have hpos' := toBids_pos V bids' hval'
  have htrue := mechPinchFull_truthful_util_ge V hV bids hval i hi
  have hR_len : R.length = start := List.length_map ..
  have hbs'_eq : bs' = R ++ toBids fakes := List.map_append ..
  have haAll_ge : maxKind Bundle.A bs' ≥ aO := by rw [hbs'_eq, maxKind_append]; exact Nat.le_max_left ..
  have hbAll_ge : maxKind Bundle.B bs' ≥ bO := by rw [hbs'_eq, maxKind_append]; exact Nat.le_max_left ..
  have habAll_ge : maxKind Bundle.AB bs' ≥ abO := by rw [hbs'_eq, maxKind_append]; exact Nat.le_max_left ..
  have hspA := top2Kind_spec Bundle.A bs' hpos'
  have hspB := top2Kind_spec Bundle.B bs' hpos'
  have hspAB := top2Kind_spec Bundle.AB bs' hpos'
  have hnn : ∀ j, (mechPinchFull V).pay bids' j ≥ 0 := mechPinchFull_pay_nonneg V bids'
  have hsp_nn : sumPays (mechPinchFull V) bids' start fakes.length ≥ 0 := by
    have haux : ∀ s l, sumPays (mechPinchFull V) bids' s l ≥ 0 := by
      intro s l; induction l generalizing s with
      | zero => unfold sumPays; omega
      | succ l' ihl => unfold sumPays; have := hnn s; have := ihl (s + 1); omega
    exact haux start fakes.length
  -- Shortcut when fake utility <= 0
  have hzero_case : ∀ (gA gB : Bool), valOfFull tb gA gB = 0 →
      agentUtil (mechPinchFull V) bids i tb ≥
        (valOfFull tb gA gB : Int) - sumPays (mechPinchFull V) bids' start fakes.length := by
    intro gA gB hv0; rw [hv0]; have hu := htrue.1; dsimp only [tb] at hu ⊢; omega
  -- Helper: if winner idx `j < start` in `bs'`, its value `≤ maxKind knd R`
  have hlt_start_le : ∀ knd (j : Nat) (hj : j < bs'.length), j < start → bs'[j].kind = knd →
      bs'[j].val ≤ maxKind knd R := by
    intro knd j hj hjs hjk
    have hjR : j < R.length := by omega
    have heqR : bs'[j] = R[j] := by simp only [hbs'_eq]; exact List.getElem_append_left hjR
    rw [heqR] at hjk ⊢
    have hmem : ∀ (l : List Bid) (x : Nat) (hx : x < l.length), l[x].kind = knd → l[x].val ≤ maxKind knd l := by
      intro l; induction l with
      | nil => intro _ h; simp at h
      | cons y ys ihy =>
        intro x hx hxk; cases x with
        | zero =>
          simp only [List.getElem_cons_zero] at hxk ⊢
          simp only [maxKind, hxk, beq_self_eq_true, ↓reduceIte]
          exact Nat.le_max_left ..
        | succ x' => simp only [List.getElem_cons_succ] at hxk ⊢; simp only [maxKind]; have := ihy x' (by simp at hx; omega) hxk; omega
    exact hmem R j hjR hjk
  -- Helper: if winner idx `j ≥ start` in `bs'`, then `maxKindExcept knd j bs' 0 ≥ maxKind knd R`
  have hge_start_ex : ∀ knd (j : Nat), j ≥ start → maxKindExcept knd j bs' 0 ≥ maxKind knd R := by
    intro knd j hjs
    rw [hbs'_eq]
    exact maxKindExcept_append_ge_left knd j R (toBids fakes) 0 (by omega)
  -- Helper: given payment lower bound `sumPays ≥ tau`, close the FNP inequality for matching kind!
  have hclose_A : tb.2.1 = Bundle.A →
      sumPays (mechPinchFull V) bids' start fakes.length ≥ (tauA V aO bO abO : Int) →
      ∀ gA gB, agentUtil (mechPinchFull V) bids i tb ≥ (valOfFull tb gA gB : Int) - sumPays (mechPinchFull V) bids' start fakes.length := by
    intro hk hpay gA gB
    have hvle : valOfFull tb gA gB ≤ tb.2.2 := by unfold valOfFull toBid valOf; rw [hk]; cases gA <;> simp
    have hu := htrue.2.1 hk
    dsimp only [tb, aO, bO, abO, R, Rfull] at hu hpay hvle ⊢; omega
  have hclose_B : tb.2.1 = Bundle.B →
      sumPays (mechPinchFull V) bids' start fakes.length ≥ (tauB V aO bO abO : Int) →
      ∀ gA gB, agentUtil (mechPinchFull V) bids i tb ≥ (valOfFull tb gA gB : Int) - sumPays (mechPinchFull V) bids' start fakes.length := by
    intro hk hpay gA gB
    have hvle : valOfFull tb gA gB ≤ tb.2.2 := by unfold valOfFull toBid valOf; rw [hk]; cases gB <;> simp
    have hu := htrue.2.2.1 hk
    dsimp only [tb, aO, bO, abO, R, Rfull] at hu hpay hvle ⊢; omega
  have hclose_AB : tb.2.1 = Bundle.AB →
      sumPays (mechPinchFull V) bids' start fakes.length ≥ (tauAB V aO bO abO : Int) →
      ∀ gA gB, agentUtil (mechPinchFull V) bids i tb ≥ (valOfFull tb gA gB : Int) - sumPays (mechPinchFull V) bids' start fakes.length := by
    intro hk hpay gA gB
    have hvle : valOfFull tb gA gB ≤ tb.2.2 := by unfold valOfFull toBid valOf; rw [hk]; cases gA <;> cases gB <;> simp
    have hu := htrue.2.2.2 hk
    dsimp only [tb, aO, bO, abO, R, Rfull] at hu hpay hvle ⊢; omega
  -- Now dispatch on `mechPinch V bs'` outcomes!
  have hblen : bs'.length = start + fakes.length := by
    simp only [bs', toBids, List.length_map, bids', List.length_append, start]
  have halloc_def : (mechPinchFull V).alloc bids' = (mechPinch V bs').1 := rfl
  have hpay_def : ∀ j, (mechPinchFull V).pay bids' j = ((mechPinch V bs').2.getD j 0 : Int) := fun _ => rfl
  generalize hA_eq : top2Kind Bundle.A bs' = tA
  rcases tA with ⟨a1, ia, a2⟩
  generalize hB_eq : top2Kind Bundle.B bs' = tB
  rcases tB with ⟨b1, ib, b2⟩
  generalize hAB_eq : top2Kind Bundle.AB bs' = tAB
  rcases tAB with ⟨ab1, iab, ab2⟩
  rw [hA_eq] at hspA; rw [hB_eq] at hspB; rw [hAB_eq] at hspAB
  dsimp only at hspA hspB hspAB
  have ha1_ge : a1 ≥ aO := by rw [hspA.2.2.1]; exact haAll_ge
  have hb1_ge : b1 ≥ bO := by rw [hspB.2.2.1]; exact hbAll_ge
  have hab1_ge : ab1 ≥ abO := by rw [hspAB.2.2.1]; exact habAll_ge
  have hF_A := fnp_A_bidder_all_splits V aO bO abO a1 b1 ab1 hV habO_le ha1_ge hb1_ge hab1_ge
  have hF_B := fnp_B_bidder_all_splits V aO bO abO a1 b1 ab1 hV habO_le ha1_ge hb1_ge hab1_ge
  have hF_AB := fnp_AB_bidder_all_splits V aO bO abO a1 b1 ab1 hV habO_le ha1_ge hb1_ge hab1_ge
  by_cases hsp : canSplit V a1 b1 ab1 = true
  · -- Outcome 1: SPLIT (ia gets A, ib gets B)
    have ha_eq : (mechPinchFull V).alloc bids' = ⟨ia, ib⟩ := by
      change (mechPinch V bs').1 = _; unfold mechPinch; rw [hA_eq, hB_eq, hAB_eq]; dsimp only; simp only [hsp, ↓reduceIte]
    have hp_eq : ∀ j, j < bs'.length → (mechPinchFull V).pay bids' j =
        ((if some j == ia then max a2 (splitThresh V b1 ab1)
          else if some j == ib then max b2 (splitThresh V a1 ab1) else 0) : Int) := by
      intro j hj; rw [hpay_def]; unfold mechPinch; rw [hA_eq, hB_eq, hAB_eq]; simp only [hsp, ↓reduceIte]
      rw [getD_map_zipIdx _ _ j 0 hj]; simp only [Nat.zero_add]; split <;> (try split) <;> omega
    rw [ha_eq]
    have hsp_parts : a1 > 0 ∧ b1 > 0 ∧ mOf V * b1 > kOf V * ab1 ∧ mOf V * a1 > kOf V * ab1 ∧ a1 + b1 > ab1 := by
      unfold canSplit at hsp; simp at hsp; exact hsp
    cases hia : ia with
    | none => have := hspA.2.1.mpr hia; omega
    | some jA =>
      cases hib : ib with
      | none => have := hspB.2.1.mpr hib; omega
      | some jB =>
        rcases hspA.2.2.2.1 jA hia with ⟨hjA, hkA_j, hvA_j, ha2_ex⟩
        rcases hspB.2.2.2.1 jB hib with ⟨hjB, hkB_j, hvB_j, hb2_ex⟩
        have hneAB : jA ≠ jB := by intro h; subst h; rw [hkA_j] at hkB_j; cases hkB_j
        by_cases hAfake : start ≤ jA
        · by_cases hBfake : start ≤ jB
          · -- BOTH ia and ib are fakes!
            have ha2_ge : a2 ≥ aO := by rw [ha2_ex]; exact hge_start_ex Bundle.A jA hAfake
            have hb2_ge : b2 ≥ bO := by rw [hb2_ex]; exact hge_start_ex Bundle.B jB hBfake
            have hpA : (mechPinchFull V).pay bids' jA = (max a2 (splitThresh V b1 ab1) : Int) := by
              rw [hp_eq jA hjA, hia]; simp
            have hpB : (mechPinchFull V).pay bids' jB = (max b2 (splitThresh V a1 ab1) : Int) := by
              rw [hp_eq jB hjB, hia, hib]; simp [Ne.symm hneAB]
            have hsum := sumPays_ge_two (mechPinchFull V) bids' hnn start fakes.length jA jB hneAB
              hAfake (by omega) hBfake (by omega)
            rw [hpA, hpB] at hsum
            cases htk : tb.2.1 with
            | A => exact hclose_A htk (by omega) _ _
            | B => exact hclose_B htk (by omega) _ _
            | AB => exact hclose_AB htk (by omega) _ _
          · -- ONLY ia is a fake (ib < start is a rival, so b1 = bO!)
            have hb1_le : b1 ≤ bO := by rw [← hvB_j]; exact hlt_start_le Bundle.B jB hjB (by omega) hkB_j
            have hb1_eq : b1 = bO := by omega
            have ha2_ge : a2 ≥ aO := by rw [ha2_ex]; exact hge_start_ex Bundle.A jA hAfake
            have hpA : (mechPinchFull V).pay bids' jA = (max a2 (splitThresh V b1 ab1) : Int) := by
              rw [hp_eq jA hjA, hia]; simp
            have hsum := sumPays_ge_one (mechPinchFull V) bids' hnn start fakes.length jA hAfake (by omega)
            rw [hpA] at hsum
            have hgB_f : anyGotB ⟨some jA, some jB⟩ start fakes.length = false := by
              unfold anyGotB; simp; omega
            cases htk : tb.2.1 with
            | A =>
              have htauA := hF_A.2.2.1 (by omega) (by rw [← hb1_eq]; exact hsp_parts.2.2.1)
              rw [hb1_eq] at hsum
              exact hclose_A htk (by omega) _ _
            | B => exact hzero_case _ _ (by unfold valOfFull toBid valOf; rw [htk, hgB_f]; rfl)
            | AB => exact hzero_case _ _ (by unfold valOfFull toBid valOf; rw [htk, hgB_f]; simp)
        · by_cases hBfake : start ≤ jB
          · -- ONLY ib is a fake (ia < start is a rival, so a1 = aO!)
            have ha1_le : a1 ≤ aO := by rw [← hvA_j]; exact hlt_start_le Bundle.A jA hjA (by omega) hkA_j
            have ha1_eq : a1 = aO := by omega
            have hb2_ge : b2 ≥ bO := by rw [hb2_ex]; exact hge_start_ex Bundle.B jB hBfake
            have hpB : (mechPinchFull V).pay bids' jB = (max b2 (splitThresh V a1 ab1) : Int) := by
              rw [hp_eq jB hjB, hia, hib]; simp [Ne.symm hneAB]
            have hsum := sumPays_ge_one (mechPinchFull V) bids' hnn start fakes.length jB hBfake (by omega)
            rw [hpB] at hsum
            have hgA_f : anyGotA ⟨some jA, some jB⟩ start fakes.length = false := by
              unfold anyGotA; simp; omega
            cases htk : tb.2.1 with
            | A => exact hzero_case _ _ (by unfold valOfFull toBid valOf; rw [htk, hgA_f]; rfl)
            | B =>
              have htauB := hF_B.2.2.1 (by omega) (by rw [← ha1_eq]; exact hsp_parts.2.2.2.1)
              rw [ha1_eq] at hsum
              exact hclose_B htk (by omega) _ _
            | AB => exact hzero_case _ _ (by unfold valOfFull toBid valOf; rw [htk, hgA_f]; simp)
          · -- NEITHER ia nor ib is a fake!
            have hgA_f : anyGotA ⟨some jA, some jB⟩ start fakes.length = false := by unfold anyGotA; simp; omega
            have hgB_f : anyGotB ⟨some jA, some jB⟩ start fakes.length = false := by unfold anyGotB; simp; omega
            exact hzero_case _ _ (by unfold valOfFull toBid valOf; rw [hgA_f, hgB_f]; cases tb.2.1 <;> rfl)
  · -- Outcome 2: NO SPLIT
    have hnsp : canSplit V a1 b1 ab1 = false := by
      cases h : canSplit V a1 b1 ab1
      · rfl
      · exact absurd h hsp
    by_cases hz : a1 = 0 ∧ b1 = 0 ∧ ab1 = 0
    · have ha_eq : (mechPinchFull V).alloc bids' = ⟨none, none⟩ := by
        change (mechPinch V bs').1 = _; unfold mechPinch; rw [hA_eq, hB_eq, hAB_eq]; dsimp only; rw [hnsp]; simp only [Bool.false_eq_true, ↓reduceIte, hz, and_self]
      rw [ha_eq]
      exact hzero_case _ _ (by unfold anyGotA anyGotB valOfFull toBid valOf; cases tb.2.1 <;> rfl)
    · by_cases hAwin : a1 ≥ b1 ∧ a1 ≥ ab1
      · -- Single A winner ia
        have ha_eq : (mechPinchFull V).alloc bids' = ⟨ia, none⟩ := by
          change (mechPinch V bs').1 = _; unfold mechPinch; rw [hA_eq, hB_eq, hAB_eq]; dsimp only; simp only [hnsp, Bool.false_eq_true, ↓reduceIte, hz, hAwin, and_self]
        have hp_eq : ∀ j, j < bs'.length → (mechPinchFull V).pay bids' j =
            ((if some j == ia then max a2 (max b1 ab1) else 0) : Int) := by
          intro j hj; rw [hpay_def]; unfold mechPinch; rw [hA_eq, hB_eq, hAB_eq]; simp only [hnsp, Bool.false_eq_true, ↓reduceIte, hz, hAwin, and_self]
          rw [getD_map_zipIdx _ _ j 0 hj]; simp only [Nat.zero_add]; split <;> omega
        rw [ha_eq]
        cases hia : ia with
        | none => exact hzero_case _ _ (by unfold anyGotA anyGotB valOfFull toBid valOf; cases tb.2.1 <;> rfl)
        | some jA =>
          rcases hspA.2.2.2.1 jA hia with ⟨hjA, _, _, ha2_ex⟩
          by_cases hAfake : start ≤ jA
          · have ha2_ge : a2 ≥ aO := by rw [ha2_ex]; exact hge_start_ex Bundle.A jA hAfake
            have hpA : (mechPinchFull V).pay bids' jA = (max a2 (max b1 ab1) : Int) := by
              rw [hp_eq jA hjA, hia]; simp
            have hsum := sumPays_ge_one (mechPinchFull V) bids' hnn start fakes.length jA hAfake (by omega)
            rw [hpA] at hsum
            cases htk : tb.2.1 with
            | A => exact hclose_A htk (by have := hF_A.1; omega) _ _
            | B => exact hzero_case _ _ (by unfold anyGotB valOfFull toBid valOf; rw [htk]; rfl)
            | AB => exact hzero_case _ _ (by unfold anyGotB valOfFull toBid valOf; rw [htk]; simp)
          · have hgA_f : anyGotA ⟨some jA, none⟩ start fakes.length = false := by unfold anyGotA; simp; omega
            exact hzero_case _ _ (by unfold anyGotB valOfFull toBid valOf; rw [hgA_f]; cases tb.2.1 <;> rfl)
      · by_cases hBwin : b1 ≥ a1 ∧ b1 ≥ ab1
        · -- Single B winner ib
          have ha_eq : (mechPinchFull V).alloc bids' = ⟨none, ib⟩ := by
            change (mechPinch V bs').1 = _; unfold mechPinch; rw [hA_eq, hB_eq, hAB_eq]; dsimp only; simp only [hnsp, Bool.false_eq_true, ↓reduceIte, hz, hAwin, hBwin, and_self]
          have hp_eq : ∀ j, j < bs'.length → (mechPinchFull V).pay bids' j =
              ((if some j == ib then max b2 (max a1 ab1) else 0) : Int) := by
            intro j hj; rw [hpay_def]; unfold mechPinch; rw [hA_eq, hB_eq, hAB_eq]; simp only [hnsp, Bool.false_eq_true, ↓reduceIte, hz, hAwin, hBwin, and_self]
            rw [getD_map_zipIdx _ _ j 0 hj]; simp only [Nat.zero_add]; split <;> omega
          rw [ha_eq]
          cases hib : ib with
          | none => exact hzero_case _ _ (by unfold anyGotA anyGotB valOfFull toBid valOf; cases tb.2.1 <;> rfl)
          | some jB =>
            rcases hspB.2.2.2.1 jB hib with ⟨hjB, _, _, hb2_ex⟩
            by_cases hBfake : start ≤ jB
            · have hb2_ge : b2 ≥ bO := by rw [hb2_ex]; exact hge_start_ex Bundle.B jB hBfake
              have hpB : (mechPinchFull V).pay bids' jB = (max b2 (max a1 ab1) : Int) := by
                rw [hp_eq jB hjB, hib]; simp
              have hsum := sumPays_ge_one (mechPinchFull V) bids' hnn start fakes.length jB hBfake (by omega)
              rw [hpB] at hsum
              cases htk : tb.2.1 with
              | A => exact hzero_case _ _ (by unfold anyGotA valOfFull toBid valOf; rw [htk]; rfl)
              | B => exact hclose_B htk (by have := hF_B.1; omega) _ _
              | AB => exact hzero_case _ _ (by unfold anyGotA valOfFull toBid valOf; rw [htk]; simp)
            · have hgB_f : anyGotB ⟨none, some jB⟩ start fakes.length = false := by unfold anyGotB; simp; omega
              exact hzero_case _ _ (by unfold anyGotA valOfFull toBid valOf; rw [hgB_f]; cases tb.2.1 <;> rfl)
        · -- Single AB winner iab
          have ha_eq : (mechPinchFull V).alloc bids' = ⟨iab, iab⟩ := by
            change (mechPinch V bs').1 = _; unfold mechPinch; rw [hA_eq, hB_eq, hAB_eq]; dsimp only; simp only [hnsp, Bool.false_eq_true, ↓reduceIte, hz, hAwin, hBwin]
          have hp_eq : ∀ j, j < bs'.length → (mechPinchFull V).pay bids' j =
              ((if some j == iab then tauAB V a1 b1 ab2 else 0) : Int) := by
            intro j hj; rw [hpay_def]; unfold mechPinch; rw [hA_eq, hB_eq, hAB_eq]; simp only [hnsp, Bool.false_eq_true, ↓reduceIte, hz, hAwin, hBwin]
            rw [getD_map_zipIdx _ _ j 0 hj]; simp only [Nat.zero_add]; split <;> omega
          rw [ha_eq]
          cases hiab : iab with
          | none => exact hzero_case _ _ (by unfold anyGotA anyGotB valOfFull toBid valOf; cases tb.2.1 <;> rfl)
          | some jAB =>
            rcases hspAB.2.2.2.1 jAB hiab with ⟨hjAB, _, _, hab2_ex⟩
            by_cases hABfake : start ≤ jAB
            · have hab2_ge : ab2 ≥ abO := by rw [hab2_ex]; exact hge_start_ex Bundle.AB jAB hABfake
              have htab_mono : tauAB V a1 b1 ab2 ≥ tauAB V a1 b1 abO := by unfold tauAB; omega
              have hpAB : (mechPinchFull V).pay bids' jAB = (tauAB V a1 b1 ab2 : Int) := by
                rw [hp_eq jAB hjAB, hiab]; simp
              have hsum := sumPays_ge_one (mechPinchFull V) bids' hnn start fakes.length jAB hABfake (by omega)
              rw [hpAB] at hsum
              cases htk : tb.2.1 with
              | A => exact hclose_A htk (by have := hF_A.2.1; omega) _ _
              | B => exact hclose_B htk (by have := hF_B.2.1; omega) _ _
              | AB => exact hclose_AB htk (by have := hF_AB.1; omega) _ _
            · have hgA_f : anyGotA ⟨some jAB, some jAB⟩ start fakes.length = false := by unfold anyGotA; simp; omega
              have hgB_f : anyGotB ⟨some jAB, some jAB⟩ start fakes.length = false := by unfold anyGotB; simp; omega
              exact hzero_case _ _ (by unfold valOfFull toBid valOf; rw [hgA_f, hgB_f]; cases tb.2.1 <;> rfl)

/-- Universal DSIC for `mechPinchFull V`: immediate corollary of `IsFNP` (exact same `s = 1` argument at index `i`,
    since `bids.set i b'` has the exact same rival set `R = (bids.eraseIdx i)` and single bid `b'` at index `i`!). -/
theorem mechPinchFull_dsic (V : Nat) (hV : V ≥ 3) : IsDSIC (mechPinchFull V) := by
  intro bids hval i hi b' hb'
  let bids' := bids.set i b'
  have hval' : validProfile V bids' := validProfile_set hval i b' hb'
  have hpos' := toBids_pos V bids' hval'
  have hlen' : bids'.length = bids.length := List.length_set ..
  have htrue := mechPinchFull_truthful_util_ge V hV bids hval i hi
  let R := toBids (bids.eraseIdx i)
  let bs' := toBids bids'
  let aO := maxKind Bundle.A R
  let bO := maxKind Bundle.B R
  let abO := maxKind Bundle.AB R
  let tb := bids[i]
  have habO_le : abO ≤ V := maxKind_le_V Bundle.AB V (bids.eraseIdx i) (validProfile_eraseIdx hval i)
  -- Key identity: `bids'.eraseIdx i = bids.eraseIdx i` -> `maxKindExcept knd i bs' 0 = maxKind knd R`!
  have her_set : bids'.eraseIdx i = bids.eraseIdx i := eraseIdx_set_self bids i b'
  have hex_eq : ∀ knd, maxKindExcept knd i bs' 0 = maxKind knd R := by
    intro knd
    have h1 := maxKindExcept_eq_maxKind_eraseIdx knd bs' i 0
    simp only [Nat.zero_add] at h1
    rw [h1]
    unfold bs' R toBids; rw [← map_eraseIdx, her_set]
  have hge_O : ∀ knd, maxKind knd bs' ≥ maxKind knd R := by
    intro knd
    have hle : ∀ (l : List Bid) (skip k : Nat), maxKindExcept knd skip l k ≤ maxKind knd l := by
      intro l; induction l with
      | nil => intros; simp [maxKindExcept, maxKind]
      | cons x xs ihx =>
        intro skip k; simp only [maxKindExcept, maxKind]
        have := ihx skip (k + 1)
        by_cases h1 : k ≠ skip <;> by_cases h2 : (x.kind == knd) = true <;> simp [h1, h2] <;> omega
    rw [← hex_eq knd]; exact hle bs' i 0
  have hspA := top2Kind_spec Bundle.A bs' hpos'
  have hspB := top2Kind_spec Bundle.B bs' hpos'
  have hspAB := top2Kind_spec Bundle.AB bs' hpos'
  have hnn : (mechPinchFull V).pay bids' i ≥ 0 := mechPinchFull_pay_nonneg V bids' i
  have hzero_c : ∀ gA gB, valOfFull tb gA gB = 0 →
      agentUtil (mechPinchFull V) bids i tb ≥ (valOfFull tb gA gB : Int) - (mechPinchFull V).pay bids' i := by
    intro gA gB hv0; rw [hv0]; have hu := htrue.1; dsimp only [tb] at hu ⊢; omega
  have halloc_def : (mechPinchFull V).alloc bids' = (mechPinch V bs').1 := rfl
  have hpay_def : (mechPinchFull V).pay bids' i = ((mechPinch V bs').2.getD i 0 : Int) := rfl
  generalize hA_eq : top2Kind Bundle.A bs' = tA
  rcases tA with ⟨a1, ia, a2⟩
  generalize hB_eq : top2Kind Bundle.B bs' = tB
  rcases tB with ⟨b1, ib, b2⟩
  generalize hAB_eq : top2Kind Bundle.AB bs' = tAB
  rcases tAB with ⟨ab1, iab, ab2⟩
  rw [hA_eq] at hspA; rw [hB_eq] at hspB; rw [hAB_eq] at hspAB
  dsimp only at hspA hspB hspAB
  have ha1_ge : a1 ≥ aO := by rw [hspA.2.2.1]; exact hge_O Bundle.A
  have hb1_ge : b1 ≥ bO := by rw [hspB.2.2.1]; exact hge_O Bundle.B
  have hab1_ge : ab1 ≥ abO := by rw [hspAB.2.2.1]; exact hge_O Bundle.AB
  have hF_A := fnp_A_bidder_all_splits V aO bO abO a1 b1 ab1 hV habO_le ha1_ge hb1_ge hab1_ge
  have hF_B := fnp_B_bidder_all_splits V aO bO abO a1 b1 ab1 hV habO_le ha1_ge hb1_ge hab1_ge
  have hF_AB := fnp_AB_bidder_all_splits V aO bO abO a1 b1 ab1 hV habO_le ha1_ge hb1_ge hab1_ge
  have hne_idx_le : ∀ knd (j : Nat) (hj : j < bs'.length), j ≠ i → bs'[j].kind = knd → bs'[j].val ≤ maxKind knd R := by
    intro knd j hj hne hjk
    rw [← hex_eq knd]
    have haux : ∀ (l : List Bid) (skip k j0 : Nat) (hj0 : j0 < l.length), k + j0 ≠ skip → l[j0].kind = knd →
        l[j0].val ≤ maxKindExcept knd skip l k := by
      intro l; induction l with
      | nil => intro _ _ _ h; simp at h
      | cons x xs ihx =>
        intro skip k j0 hj0 hne0 hxk; cases j0 with
        | zero =>
          simp only [Nat.add_zero] at hne0; simp only [List.getElem_cons_zero] at hxk ⊢
          simp only [maxKindExcept, hne0, hxk, ne_eq, not_false_eq_true, beq_self_eq_true, and_self, ↓reduceIte]
          exact Nat.le_max_left ..
        | succ j' => simp at hxk ⊢; simp only [maxKindExcept]; have := ihx skip (k + 1) j' (by simp at hj0; omega) (by omega) hxk; omega
    exact haux bs' i 0 j hj (by omega) hjk
  have hclose_dA : tb.2.1 = Bundle.A → ∀ (gA gB : Bool) (p : Nat), p ≥ tauA V aO bO abO →
      agentUtil (mechPinchFull V) bids i tb ≥ (valOfFull tb gA gB : Int) - (p : Int) := by
    intro hk gA gB p hp
    have hvle : valOfFull tb gA gB ≤ tb.2.2 := by unfold valOfFull toBid valOf; rw [hk]; cases gA <;> simp
    have hu := htrue.2.1 hk; dsimp only [tb, aO, bO, abO, R] at hu hp hvle ⊢; omega
  have hclose_dB : tb.2.1 = Bundle.B → ∀ (gA gB : Bool) (p : Nat), p ≥ tauB V aO bO abO →
      agentUtil (mechPinchFull V) bids i tb ≥ (valOfFull tb gA gB : Int) - (p : Int) := by
    intro hk gA gB p hp
    have hvle : valOfFull tb gA gB ≤ tb.2.2 := by unfold valOfFull toBid valOf; rw [hk]; cases gB <;> simp
    have hu := htrue.2.2.1 hk; dsimp only [tb, aO, bO, abO, R] at hu hp hvle ⊢; omega
  have hclose_dAB : tb.2.1 = Bundle.AB → ∀ (gA gB : Bool) (p : Nat), p ≥ tauAB V aO bO abO →
      agentUtil (mechPinchFull V) bids i tb ≥ (valOfFull tb gA gB : Int) - (p : Int) := by
    intro hk gA gB p hp
    have hvle : valOfFull tb gA gB ≤ tb.2.2 := by unfold valOfFull toBid valOf; rw [hk]; cases gA <;> cases gB <;> simp
    have hu := htrue.2.2.2 hk; dsimp only [tb, aO, bO, abO, R] at hu hp hvle ⊢; omega
  have hzero_d : ∀ (gA gB : Bool) (p : Nat), valOfFull tb gA gB = 0 →
      agentUtil (mechPinchFull V) bids i tb ≥ (valOfFull tb gA gB : Int) - (p : Int) := by
    intro gA gB p hv0; rw [hv0]; have hu := htrue.1; dsimp only [tb] at hu ⊢; omega
  have hi_bs : i < bs'.length := by simp only [bs', toBids, List.length_map]; omega
  change agentUtil (mechPinchFull V) bids i tb ≥
    (valOfFull tb (gotA ((mechPinchFull V).alloc bids') i) (gotB ((mechPinchFull V).alloc bids') i) : Int) * (1 : Nat) - (mechPinchFull V).pay bids' i
  simp only [Int.ofNat_one, Int.mul_one]
  rw [halloc_def, hpay_def]
  by_cases hsp : canSplit V a1 b1 ab1 = true
  · have hsp_parts : a1 > 0 ∧ b1 > 0 ∧ mOf V * b1 > kOf V * ab1 ∧ mOf V * a1 > kOf V * ab1 ∧ a1 + b1 > ab1 := by
      unfold canSplit at hsp; simp at hsp; exact hsp
    unfold mechPinch; rw [hA_eq, hB_eq, hAB_eq]; dsimp only; simp only [hsp, ↓reduceIte]
    rw [getD_map_zipIdx _ _ i 0 hi_bs]; dsimp only; rw [Nat.zero_add]
    by_cases hia : (some i == ia) = true
    · have hia_eq : ia = some i := (beq_iff_eq.mp hia).symm
      rcases hspA.2.2.2.1 i hia_eq with ⟨_, hkA_i, _, ha2_ex⟩
      have ha2_eq : a2 = aO := by rw [ha2_ex, hex_eq]
      cases hib : ib with
      | none => have := hspB.2.1.mpr hib; omega
      | some jB =>
        rcases hspB.2.2.2.1 jB hib with ⟨hjB, hkB_j, hvB_j, _⟩
        have hne : jB ≠ i := by intro h; subst h; rw [hkA_i] at hkB_j; cases hkB_j
        have hb1_eq : b1 = bO := by have := hne_idx_le Bundle.B jB hjB hne hkB_j; omega
        have hgB : gotB ⟨some i, some jB⟩ i = false := by unfold gotB; simp [hne]
        rw [hia]; simp only [↓reduceIte, hia_eq, hgB]
        cases htk : tb.2.1 with
        | A =>
          have htauA := hF_A.2.2.1 (by omega) (by rw [← hb1_eq]; exact hsp_parts.2.2.1)
          rw [ha2_eq, hb1_eq]; exact hclose_dA htk _ _ _ htauA
        | B => exact hzero_d _ _ _ (by unfold valOfFull toBid valOf; rw [htk]; rfl)
        | AB => exact hzero_d _ _ _ (by unfold valOfFull toBid valOf; rw [htk]; simp)
    · by_cases hib : (some i == ib) = true
      · have hib_eq : ib = some i := (beq_iff_eq.mp hib).symm
        rcases hspB.2.2.2.1 i hib_eq with ⟨_, hkB_i, _, hb2_ex⟩
        have hb2_eq : b2 = bO := by rw [hb2_ex, hex_eq]
        cases hia_c : ia with
        | none => have := hspA.2.1.mpr hia_c; omega
        | some jA =>
          rcases hspA.2.2.2.1 jA hia_c with ⟨hjA, hkA_j, hvA_j, _⟩
          have hne : jA ≠ i := by intro h; subst h; rw [hkB_i] at hkA_j; cases hkA_j
          have ha1_eq : a1 = aO := by have := hne_idx_le Bundle.A jA hjA hne hkA_j; omega
          have hgA : gotA ⟨some jA, some i⟩ i = false := by unfold gotA; simp [hne]
          rw [hia_c] at hia; rw [hib]; simp only [hia, ↓reduceIte, hib_eq, hgA]
          cases htk : tb.2.1 with
          | A => exact hzero_d _ _ _ (by unfold valOfFull toBid valOf; rw [htk]; rfl)
          | B =>
            have htauB := hF_B.2.2.1 (by omega) (by rw [← ha1_eq]; exact hsp_parts.2.2.2.1)
            rw [hb2_eq, ha1_eq]; exact hclose_dB htk _ _ _ htauB
          | AB => exact hzero_d _ _ _ (by unfold valOfFull toBid valOf; rw [htk]; simp)
      · have hgA : gotA ⟨ia, ib⟩ i = false := by unfold gotA; cases ia <;> simp_all [beq_iff_eq]; intro h; exact hia h.symm
        have hgB : gotB ⟨ia, ib⟩ i = false := by unfold gotB; cases ib <;> simp_all [beq_iff_eq]; intro h; exact hib h.symm
        exact hzero_d _ _ _ (by rw [hgA, hgB]; unfold valOfFull toBid valOf; cases tb.2.1 <;> rfl)
  · unfold mechPinch; rw [hA_eq, hB_eq, hAB_eq]; dsimp only; simp only [hsp, Bool.false_eq_true, ↓reduceIte]
    by_cases hz : a1 = 0 ∧ b1 = 0 ∧ ab1 = 0
    · simp only [hz, and_self, ↓reduceIte]
      exact hzero_d _ _ _ (by unfold gotA gotB valOfFull toBid valOf; cases tb.2.1 <;> rfl)
    · simp only [hz, ↓reduceIte]
      by_cases hAwin : a1 ≥ b1 ∧ a1 ≥ ab1
      · simp only [hAwin, and_self, ↓reduceIte]
        rw [getD_map_zipIdx _ _ i 0 hi_bs]; dsimp only; rw [Nat.zero_add]
        by_cases hia : (some i == ia) = true
        · have hia_eq : ia = some i := (beq_iff_eq.mp hia).symm
          rcases hspA.2.2.2.1 i hia_eq with ⟨_, _, _, ha2_ex⟩
          have ha2_eq : a2 = aO := by rw [ha2_ex, hex_eq]
          rw [hia]; simp only [↓reduceIte, hia_eq]
          have hgB : gotB ⟨some i, none⟩ i = false := by simp [gotB]
          rw [hgB]
          cases htk : tb.2.1 with
          | A => rw [ha2_eq]; exact hclose_dA htk _ _ _ hF_A.1
          | B => exact hzero_d _ _ _ (by unfold valOfFull toBid valOf; rw [htk]; rfl)
          | AB => exact hzero_d _ _ _ (by unfold valOfFull toBid valOf; rw [htk]; simp)
        · have hgA : gotA ⟨ia, none⟩ i = false := by unfold gotA; cases ia <;> simp_all [beq_iff_eq]; intro h; exact hia h.symm
          have hgB : gotB ⟨ia, none⟩ i = false := by simp [gotB]
          exact hzero_d _ _ _ (by rw [hgA, hgB]; unfold valOfFull toBid valOf; cases tb.2.1 <;> rfl)
      · simp only [hAwin, ↓reduceIte]
        by_cases hBwin : b1 ≥ a1 ∧ b1 ≥ ab1
        · simp only [hBwin, and_self, ↓reduceIte]
          rw [getD_map_zipIdx _ _ i 0 hi_bs]; dsimp only; rw [Nat.zero_add]
          by_cases hib : (some i == ib) = true
          · have hib_eq : ib = some i := (beq_iff_eq.mp hib).symm
            rcases hspB.2.2.2.1 i hib_eq with ⟨_, _, _, hb2_ex⟩
            have hb2_eq : b2 = bO := by rw [hb2_ex, hex_eq]
            rw [hib]; simp only [↓reduceIte, hib_eq]
            have hgA : gotA ⟨none, some i⟩ i = false := by simp [gotA]
            rw [hgA]
            cases htk : tb.2.1 with
            | A => exact hzero_d _ _ _ (by unfold valOfFull toBid valOf; rw [htk]; rfl)
            | B => rw [hb2_eq]; exact hclose_dB htk _ _ _ hF_B.1
            | AB => exact hzero_d _ _ _ (by unfold valOfFull toBid valOf; rw [htk]; simp)
          · have hgA : gotA ⟨none, ib⟩ i = false := by simp [gotA]
            have hgB : gotB ⟨none, ib⟩ i = false := by unfold gotB; cases ib <;> simp_all [beq_iff_eq]; intro h; exact hib h.symm
            exact hzero_d _ _ _ (by rw [hgA, hgB]; unfold valOfFull toBid valOf; cases tb.2.1 <;> rfl)
        · simp only [hBwin, ↓reduceIte]
          rw [getD_map_zipIdx _ _ i 0 hi_bs]; dsimp only; rw [Nat.zero_add]
          by_cases hiab : (some i == iab) = true
          · have hiab_eq : iab = some i := (beq_iff_eq.mp hiab).symm
            rcases hspAB.2.2.2.1 i hiab_eq with ⟨_, _, _, hab2_ex⟩
            have hab2_eq : ab2 = abO := by rw [hab2_ex, hex_eq]
            rw [hiab]; simp only [↓reduceIte, hiab_eq, hab2_eq]
            cases htk : tb.2.1 with
            | A => exact hclose_dA htk _ _ _ hF_A.2.1
            | B => exact hclose_dB htk _ _ _ hF_B.2.1
            | AB => exact hclose_dAB htk _ _ _ hF_AB.1
          · have hgA : gotA ⟨iab, iab⟩ i = false := by unfold gotA; cases iab <;> simp_all [beq_iff_eq]; intro h; exact hiab h.symm
            have hgB : gotB ⟨iab, iab⟩ i = false := by unfold gotB; cases iab <;> simp_all [beq_iff_eq]; intro h; exact hiab h.symm
            exact hzero_d _ _ _ (by rw [hgA, hgB]; unfold valOfFull toBid valOf; cases tb.2.1 <;> rfl)

/--
  MAIN THEOREM 2 — `mechPinchFull V` IS A FULL FNP-TIGHT MECHANISM ON `FullMechanism V 1`:
  Satisfies universal `IsNPT`, `IsIR`, `IsDSIC`, `IsFNP` (all `1 -> s` splits), achieves
  worst-case efficiency `>= (2*kOf V + 1)/(3*kOf V + 1)` on EVERY valid bid list of ANY length `n`,
  AND attains exact equality on a valid witness profile!
-/
theorem mechPinch_is_full_fnp_tight (V : Nat) (hV : V ≥ 3) :
    IsNPT (mechPinchFull V) ∧
    IsIR (mechPinchFull V) ∧
    IsDSIC (mechPinchFull V) ∧
    IsFNP (mechPinchFull V) ∧
    (∀ bids, validProfile V bids →
      totalWelfare (mechPinchFull V) bids * (3 * kOf V + 1) ≥ optWelfare bids * (2 * kOf V + 1)) ∧
    (∃ bids, validProfile V bids ∧ optWelfare bids > 0 ∧
      totalWelfare (mechPinchFull V) bids * (3 * kOf V + 1) = optWelfare bids * (2 * kOf V + 1)) := by
  refine ⟨mechPinchFull_npt V, mechPinchFull_ir V hV, mechPinchFull_dsic V hV,
          mechPinchFull_fnp V hV, mechPinchFull_efficiency V hV, ?_⟩
  exact ⟨[(0, Bundle.AB, mOf V), (1, Bundle.B, kOf V), (2, Bundle.A, mOf V)], mechPinchFull_tight_witness V hV⟩

-- ============================================================================
-- 8. ALGEBRAIC EQUIVALENCE & IWASAKI ET AL. (AAMAS 2010) GAP IDENTITY
-- ============================================================================

/--
  ALGEBRAIC EQUIVALENCE THEOREM:
  For EVERY `V >= 3` and EVERY integer `ab` in `1..V`:
      `(kOf V * ab) / mOf V + 1 = (ab + 1) / 2`  (= `ceil(ab / 2)`).
  Proves rigorously that `mechPinchFull V` is algebraically identical on `{1..V}` to the
  V-independent ceiling-rounded continuous Iwasaki ARP reserve `ceil(ab / 2)`!
  Hence the mathematical novelty of Gem #1 lies strictly in the exact discrete impossibility
  staircase `(2*kOf V + 1)/(3*kOf V + 1)` and the proof that `ceil(ab / 2)`-ARP is tight.
-/
theorem ceil_half_eq_pinch_thresh (V ab : Nat) (hV : V ≥ 3) (hlo : 1 ≤ ab) (hhi : ab ≤ V) :
    (kOf V * ab) / mOf V + 1 = (ab + 1) / 2 := by
  let k := kOf V
  have hk : k ≥ 1 := kOf_pos hV
  have hab2 : ab ≤ 2 * k + 2 := Nat.le_trans hhi (V_le_two_k_plus_two hV)
  have hM : mOf V = 2 * k + 1 := rfl
  rw [hM]
  have hMpos : 2 * k + 1 > 0 := by omega
  let q := (ab + 1) / 2
  have hq_ge : q ≥ 1 := by omega
  have hq_le : q ≤ k + 1 := by omega
  have h2kq : (2 * k + 1) * q = k * (2 * q) + q := by
    rw [Nat.add_mul, Nat.one_mul]
    have hmul : 2 * k * q = k * (2 * q) := by rw [Nat.mul_assoc, Nat.mul_left_comm]
    exact congrArg (· + q) hmul
  -- Show `(2*k + 1) * (q - 1) <= k * ab < (2*k + 1) * q`, so `(k * ab) / (2*k + 1) = q - 1`!
  have hlo_mul : (2 * k + 1) * (q - 1) ≤ k * ab := by
    have hcases : ab = 2 * q ∨ ab = 2 * q - 1 := by omega
    rcases hcases with heven | hodd
    · rw [heven]
      have h1 : (2 * k + 1) * (q - 1) + (2 * k + 1) = (2 * k + 1) * q := by
        have : q - 1 + 1 = q := by omega
        calc (2 * k + 1) * (q - 1) + (2 * k + 1) = (2 * k + 1) * (q - 1 + 1) := by rw [Nat.mul_add, Nat.mul_one]
          _ = (2 * k + 1) * q := by rw [this]
      omega
    · rw [hodd]
      have h1 : (2 * k + 1) * (q - 1) + (2 * k + 1) = (2 * k + 1) * q := by
        have : q - 1 + 1 = q := by omega
        calc (2 * k + 1) * (q - 1) + (2 * k + 1) = (2 * k + 1) * (q - 1 + 1) := by rw [Nat.mul_add, Nat.mul_one]
          _ = (2 * k + 1) * q := by rw [this]
      have h2 : k * (2 * q - 1) + k = k * (2 * q) := by
        have : 2 * q - 1 + 1 = 2 * q := by omega
        calc k * (2 * q - 1) + k = k * (2 * q - 1 + 1) := by rw [Nat.mul_add, Nat.mul_one]
          _ = k * (2 * q) := by rw [this]
      omega
  have hhi_mul : k * ab < (2 * k + 1) * q := by
    have hcases : ab = 2 * q ∨ ab = 2 * q - 1 := by omega
    rcases hcases with heven | hodd
    · rw [heven]; omega
    · rw [hodd]
      have h2 : k * (2 * q - 1) + k = k * (2 * q) := by
        have : 2 * q - 1 + 1 = 2 * q := by omega
        calc k * (2 * q - 1) + k = k * (2 * q - 1 + 1) := by rw [Nat.mul_add, Nat.mul_one]
          _ = k * (2 * q) := by rw [this]
      omega
  have hdiv_ge : q - 1 ≤ (k * ab) / (2 * k + 1) := by
    rw [Nat.le_div_iff_mul_le hMpos, Nat.mul_comm (q - 1) (2 * k + 1)]; exact hlo_mul
  have hdiv_lt : (k * ab) / (2 * k + 1) < q := by
    rw [Nat.div_lt_iff_lt_mul hMpos, Nat.mul_comm q (2 * k + 1)]; exact hhi_mul
  dsimp only [k, q] at hdiv_ge hdiv_lt ⊢
  omega

/--
  MAIN THEOREM 3 — `iwasaki2010_gap_identity`:
  Credits Iwasaki, Conitzer, Omori, Sakurai, Todo, Guo, & Yokoo (AAMAS 2010, Thm 1 & Sec 5)
  for the optimal continuous deterministic FNP efficiency ratio `2 / 3` on `m = 2` items,
  and proves the exact discrete numerator gap:
      `3 * (2 * kOf V + 1) - 2 * (3 * kOf V + 1) = 1`,
  i.e., `(2 * kOf V + 1) / (3 * kOf V + 1) - 2 / 3 = 1 / (3 * (3 * kOf V + 1)) > 0`.
-/
theorem iwasaki2010_gap_identity (V : Nat) :
    3 * (2 * kOf V + 1) - 2 * (3 * kOf V + 1) = 1 := by
  omega

-- ============================================================================
-- 8B. ARBITRARY-INTERLEAVING / PERMUTATION-CLOSED `IsFNPPerm`
--     AND EXPLICIT DISTINCT-BIDDERID NON-VACUITY WITNESS
-- ============================================================================

/-- Whether any index tagged `true` (fake identity) in `tagged` receives item A. -/
def anyGotAMask (a : Alloc) (tagged : List (Bool × FullBid)) : Bool :=
  match a.winA with
  | none => false
  | some j => match tagged[j]? with
    | some (true, _) => true
    | _ => false

/-- Whether any index tagged `true` (fake identity) in `tagged` receives item B. -/
def anyGotBMask (a : Alloc) (tagged : List (Bool × FullBid)) : Bool :=
  match a.winB with
  | none => false
  | some j => match tagged[j]? with
    | some (true, _) => true
    | _ => false

theorem anyGotAMask_eq_false_of_false (a : Alloc) (tagged : List (Bool × FullBid))
    (j : Nat) (hw : a.winA = some j) (hj : j < tagged.length) (hf : tagged[j].1 = false) :
    anyGotAMask a tagged = false := by
  unfold anyGotAMask; rw [hw]; dsimp only; rw [List.getElem?_eq_getElem hj]
  cases hp : tagged[j] with
  | mk b x => simp only [hp] at hf; subst hf; rfl

theorem anyGotBMask_eq_false_of_false (a : Alloc) (tagged : List (Bool × FullBid))
    (j : Nat) (hw : a.winB = some j) (hj : j < tagged.length) (hf : tagged[j].1 = false) :
    anyGotBMask a tagged = false := by
  unfold anyGotBMask; rw [hw]; dsimp only; rw [List.getElem?_eq_getElem hj]
  cases hp : tagged[j] with
  | mk b x => simp only [hp] at hf; subst hf; rfl

/-- Sum of payments over all indices `idx` whose entry in `tagged` is tagged `true`. -/
def sumPaysMaskAux {V D : Nat} (M : FullMechanism V D) (bids' : List FullBid) :
    List (Bool × FullBid) → Nat → Int
  | [], _ => 0
  | (isFake, _) :: rest, idx =>
      (if isFake then M.pay bids' idx else 0) + sumPaysMaskAux M bids' rest (idx + 1)

def sumPaysMask {V D : Nat} (M : FullMechanism V D) (tagged : List (Bool × FullBid)) : Int :=
  sumPaysMaskAux M (tagged.map Prod.snd) tagged 0

/--
  ARBITRARY-INTERLEAVING / PERMUTATION-CLOSED FNP (`IsFNPPerm`):
  Removes bidder `i` from `bids` and allows submitting ANY non-empty valid list of fake
  identities `fakes`, interleaved at ANY positions among ANY permutation of the rivals
  `bids.eraseIdx i`. Represented by `tagged : List (Bool × FullBid)` where `false` marks
  rivals (a `List.Perm` of `bids.eraseIdx i`) and `true` marks fakes (`fakes ≠ []`).
-/
def IsFNPPerm {V D : Nat} (M : FullMechanism V D) : Prop :=
  ∀ (bids : List FullBid), validProfile V bids →
    ∀ (i : Nat) (hi : i < bids.length) (tagged : List (Bool × FullBid)),
      let rivals := (tagged.filter (fun p => !p.1)).map Prod.snd
      let fakes  := (tagged.filter (fun p => p.1)).map Prod.snd
      let bids'  := tagged.map Prod.snd
      rivals.Perm (bids.eraseIdx i) →
      fakes ≠ [] →
      validProfile V fakes →
      agentUtil M bids i bids[i] ≥
        (valOfFull bids[i] (anyGotAMask (M.alloc bids') tagged)
                           (anyGotBMask (M.alloc bids') tagged) : Int) * D
        - sumPaysMask M tagged

theorem filter_map_tagged_false (l : List FullBid) :
    ((l.map (fun b => (false, b))).filter (fun p => !p.1)).map Prod.snd = l := by
  induction l with
  | nil => rfl
  | cons x xs ih => simp [ih]

theorem filter_map_tagged_true (l : List FullBid) :
    ((l.map (fun b => (true, b))).filter (fun p => p.1)).map Prod.snd = l := by
  induction l with
  | nil => rfl
  | cons x xs ih => simp [ih]

theorem filter_map_tagged_false_of_true (l : List FullBid) :
    ((l.map (fun b => (true, b))).filter (fun p => !p.1)).map Prod.snd = [] := by
  induction l with
  | nil => rfl
  | cons x xs ih => simp [ih]

theorem filter_map_tagged_true_of_false (l : List FullBid) :
    ((l.map (fun b => (false, b))).filter (fun p => p.1)).map Prod.snd = [] := by
  induction l with
  | nil => rfl
  | cons x xs ih => simp [ih]

theorem anyGotAMask_append_eq (a : Alloc) (rivals fakes : List FullBid) :
    anyGotAMask a (rivals.map (fun b => (false, b)) ++ fakes.map (fun b => (true, b))) =
      anyGotA a rivals.length fakes.length := by
  unfold anyGotAMask anyGotA
  cases a.winA with
  | none => rfl
  | some j =>
    dsimp only
    by_cases h1 : j < rivals.length
    · have hget : (rivals.map (fun b => (false, b)) ++ fakes.map (fun b => (true, b)))[j]? =
          some (false, rivals[j]) := by
        rw [List.getElem?_append_left (by simp [h1])]
        simp [h1]
      rw [hget]
      have hdec : decide (rivals.length ≤ j ∧ j < rivals.length + fakes.length) = false := by
        simp; omega
      exact hdec.symm
    · by_cases h2 : j < rivals.length + fakes.length
      · have hsub : j - rivals.length < fakes.length := by omega
        have hget : (rivals.map (fun b => (false, b)) ++ fakes.map (fun b => (true, b)))[j]? =
            some (true, fakes[j - rivals.length]) := by
          rw [List.getElem?_append_right (by simp; omega)]
          simp [hsub]
        rw [hget]
        have hdec : decide (rivals.length ≤ j ∧ j < rivals.length + fakes.length) = true := by
          simp; omega
        exact hdec.symm
      · have hget : (rivals.map (fun b => (false, b)) ++ fakes.map (fun b => (true, b)))[j]? = none := by
          apply List.getElem?_eq_none; simp; omega
        rw [hget]
        have hdec : decide (rivals.length ≤ j ∧ j < rivals.length + fakes.length) = false := by
          simp; omega
        exact hdec.symm

theorem anyGotBMask_append_eq (a : Alloc) (rivals fakes : List FullBid) :
    anyGotBMask a (rivals.map (fun b => (false, b)) ++ fakes.map (fun b => (true, b))) =
      anyGotB a rivals.length fakes.length := by
  unfold anyGotBMask anyGotB
  cases a.winB with
  | none => rfl
  | some j =>
    dsimp only
    by_cases h1 : j < rivals.length
    · have hget : (rivals.map (fun b => (false, b)) ++ fakes.map (fun b => (true, b)))[j]? =
          some (false, rivals[j]) := by
        rw [List.getElem?_append_left (by simp [h1])]
        simp [h1]
      rw [hget]
      have hdec : decide (rivals.length ≤ j ∧ j < rivals.length + fakes.length) = false := by
        simp; omega
      exact hdec.symm
    · by_cases h2 : j < rivals.length + fakes.length
      · have hsub : j - rivals.length < fakes.length := by omega
        have hget : (rivals.map (fun b => (false, b)) ++ fakes.map (fun b => (true, b)))[j]? =
            some (true, fakes[j - rivals.length]) := by
          rw [List.getElem?_append_right (by simp; omega)]
          simp [hsub]
        rw [hget]
        have hdec : decide (rivals.length ≤ j ∧ j < rivals.length + fakes.length) = true := by
          simp; omega
        exact hdec.symm
      · have hget : (rivals.map (fun b => (false, b)) ++ fakes.map (fun b => (true, b)))[j]? = none := by
          apply List.getElem?_eq_none; simp; omega
        rw [hget]
        have hdec : decide (rivals.length ≤ j ∧ j < rivals.length + fakes.length) = false := by
          simp; omega
        exact hdec.symm

theorem sumPaysMaskAux_false_append {V D : Nat} (M : FullMechanism V D) (bids' : List FullBid)
    (rivals : List FullBid) (rest : List (Bool × FullBid)) (k : Nat) :
    sumPaysMaskAux M bids' (rivals.map (fun b => (false, b)) ++ rest) k =
      sumPaysMaskAux M bids' rest (k + rivals.length) := by
  induction rivals generalizing k with
  | nil => simp
  | cons x xs ih =>
    simp only [List.map_cons, List.cons_append, sumPaysMaskAux, Bool.false_eq_true, ↓reduceIte,
      Int.zero_add, List.length_cons]
    rw [ih (k + 1)]
    have : k + 1 + xs.length = k + (xs.length + 1) := by omega
    rw [this]

theorem sumPaysMaskAux_true_eq {V D : Nat} (M : FullMechanism V D) (bids' : List FullBid)
    (fakes : List FullBid) (k : Nat) :
    sumPaysMaskAux M bids' (fakes.map (fun b => (true, b))) k =
      sumPays M bids' k fakes.length := by
  induction fakes generalizing k with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.map_cons, sumPaysMaskAux, ↓reduceIte, List.length_cons, sumPays]
    rw [ih (k + 1)]

/-- `IsFNPPerm` strictly generalizes `IsFNP` (taking `tagged = rivals.map (false, ·) ++ fakes.map (true, ·)`). -/
theorem IsFNPPerm_implies_IsFNP {V D : Nat} (M : FullMechanism V D) (h : IsFNPPerm M) : IsFNP M := by
  intro bids hval i hi fakes hfne hvalF
  let Rfull := bids.eraseIdx i
  let tagged := Rfull.map (fun b => (false, b)) ++ fakes.map (fun b => (true, b))
  have hriv : (tagged.filter (fun p => !p.1)).map Prod.snd = Rfull := by
    simp only [tagged, List.filter_append, List.map_append,
      filter_map_tagged_false, filter_map_tagged_false_of_true, List.append_nil]
  have hfak : (tagged.filter (fun p => p.1)).map Prod.snd = fakes := by
    simp only [tagged, List.filter_append, List.map_append,
      filter_map_tagged_true_of_false, filter_map_tagged_true, List.nil_append]
  have hmap : tagged.map Prod.snd = Rfull ++ fakes := by
    simp [tagged, List.map_append, List.map_map, Function.comp_def]
  have hinst := h bids hval i hi tagged (by rw [hriv])
    (by rw [hfak]; exact hfne) (by rw [hfak]; exact hvalF)
  dsimp only at hinst ⊢
  rw [hmap] at hinst
  rw [anyGotAMask_append_eq, anyGotBMask_append_eq] at hinst
  have hsum : sumPaysMask M tagged = sumPays M (Rfull ++ fakes) Rfull.length fakes.length := by
    unfold sumPaysMask
    rw [hmap, sumPaysMaskAux_false_append, Nat.zero_add, sumPaysMaskAux_true_eq]
  rw [hsum] at hinst
  exact hinst

theorem maxKind_perm (knd : Bundle) {l1 l2 : List Bid} (hp : l1.Perm l2) :
    maxKind knd l1 = maxKind knd l2 := by
  induction hp with
  | nil => rfl
  | cons x _ ih => simp only [maxKind, ih]
  | swap x y l => simp only [maxKind]; omega
  | trans _ _ ih1 ih2 => exact ih1.trans ih2

theorem maxKind_le_of_mem (knd : Bundle) {b : Bid} {bs : List Bid} (hmem : b ∈ bs) (hk : b.kind = knd) :
    b.val ≤ maxKind knd bs := by
  induction bs with
  | nil => cases hmem
  | cons x xs ih =>
    simp only [List.mem_cons] at hmem
    rcases hmem with rfl | hrest
    · simp only [maxKind, hk, beq_self_eq_true, ↓reduceIte]; exact Nat.le_max_left ..
    · simp only [maxKind]; exact Nat.le_trans (ih hrest) (Nat.le_max_right ..)

theorem maxKind_rivals_le_tagged (knd : Bundle) (tagged : List (Bool × FullBid)) :
    maxKind knd (toBids ((tagged.filter (fun p => !p.1)).map Prod.snd)) ≤
      maxKind knd (toBids (tagged.map Prod.snd)) := by
  induction tagged with
  | nil => simp [toBids, maxKind]
  | cons p ps ih =>
    rcases p with ⟨isFake, b⟩
    unfold toBids at ih ⊢
    cases isFake <;> simp only [List.filter_cons, Bool.not_false, Bool.not_true, ↓reduceIte,
      Bool.false_eq_true, List.map_cons, maxKind] <;> omega

theorem validProfile_tagged {V : Nat} (tagged : List (Bool × FullBid))
    (hr : validProfile V ((tagged.filter (fun p => !p.1)).map Prod.snd))
    (hf : validProfile V ((tagged.filter (fun p => p.1)).map Prod.snd)) :
    validProfile V (tagged.map Prod.snd) := by
  intro b hb
  rcases List.mem_map.mp hb with ⟨⟨isFake, b'⟩, hmem, rfl⟩
  cases isFake with
  | false =>
    apply hr b'
    exact List.mem_map.mpr ⟨(false, b'), List.mem_filter.mpr ⟨hmem, rfl⟩, rfl⟩
  | true =>
    apply hf b'
    exact List.mem_map.mpr ⟨(true, b'), List.mem_filter.mpr ⟨hmem, rfl⟩, rfl⟩

theorem maxKindExcept_ge_rivals (knd : Bundle) (skip : Nat) :
    ∀ (tagged : List (Bool × FullBid)) (k : Nat),
      (∀ (_h1 : k ≤ skip) (h2 : skip - k < tagged.length), tagged[skip - k].1 = true) →
      maxKind knd (toBids ((tagged.filter (fun p => !p.1)).map Prod.snd)) ≤
        maxKindExcept knd skip (toBids (tagged.map Prod.snd)) k
  | [], _, _ => by simp [toBids, maxKind, maxKindExcept]
  | (isFake, b) :: rest, k, hfake => by
    have hrec : maxKind knd (toBids ((rest.filter (fun p => !p.1)).map Prod.snd)) ≤
        maxKindExcept knd skip (toBids (rest.map Prod.snd)) (k + 1) := by
      apply maxKindExcept_ge_rivals knd skip rest (k + 1)
      intro h1 h2
      have hsub : skip - k = (skip - (k + 1)) + 1 := by omega
      have hlt : skip - k < ((isFake, b) :: rest).length := by simp; omega
      have h := hfake (by omega) hlt
      simp only [hsub, List.getElem_cons_succ] at h
      exact h
    cases isFake with
    | true =>
      simp only [List.filter_cons, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
        List.map_cons, toBids, maxKindExcept]
      exact Nat.le_trans hrec (Nat.le_max_right ..)
    | false =>
      have hne : k ≠ skip := by
        intro heq; subst heq
        have h := hfake (Nat.le_refl k) (by simp)
        simp at h
      unfold toBids at hrec ⊢
      simp only [List.filter_cons, Bool.not_false, ↓reduceIte, List.map_cons, maxKind, maxKindExcept,
        hne, ne_eq, not_false_eq_true, true_and]
      omega

theorem sumPaysMaskAux_nonneg {V D : Nat} (M : FullMechanism V D) (bids' : List FullBid)
    (hnn : ∀ j, M.pay bids' j ≥ 0) :
    ∀ (tagged : List (Bool × FullBid)) (k : Nat), sumPaysMaskAux M bids' tagged k ≥ 0
  | [], _ => by unfold sumPaysMaskAux; omega
  | (isFake, _) :: rest, k => by
    unfold sumPaysMaskAux
    have h1 := hnn k
    have h2 := sumPaysMaskAux_nonneg M bids' hnn rest (k + 1)
    cases isFake <;> simp <;> omega

theorem sumPaysMaskAux_ge_one {V D : Nat} (M : FullMechanism V D) (bids' : List FullBid)
    (hnn : ∀ j, M.pay bids' j ≥ 0) :
    ∀ (tagged : List (Bool × FullBid)) (k j : Nat),
      k ≤ j → (hj : j - k < tagged.length) → tagged[j - k].1 = true →
      sumPaysMaskAux M bids' tagged k ≥ M.pay bids' j
  | [], _, _, _, hj, _ => by simp at hj
  | (isFake, _) :: rest, k, j, hkj, hj, htrue => by
    unfold sumPaysMaskAux
    by_cases heq : j = k
    · subst heq
      have hf : isFake = true := by simp at htrue; exact htrue
      have hrest := sumPaysMaskAux_nonneg M bids' hnn rest (j + 1)
      rw [hf]; simp; omega
    · have hsub : j - k = (j - (k + 1)) + 1 := by omega
      have hj' : j - (k + 1) < rest.length := by simp at hj; omega
      have htrue' : rest[j - (k + 1)].1 = true := by simp [hsub] at htrue; exact htrue
      have hrec := sumPaysMaskAux_ge_one M bids' hnn rest (k + 1) j (by omega) hj' htrue'
      have hhead := hnn k
      cases isFake <;> simp <;> omega

theorem sumPaysMaskAux_ge_two {V D : Nat} (M : FullMechanism V D) (bids' : List FullBid)
    (hnn : ∀ j, M.pay bids' j ≥ 0) :
    ∀ (tagged : List (Bool × FullBid)) (k j1 j2 : Nat),
      j1 ≠ j2 →
      k ≤ j1 → (hj1 : j1 - k < tagged.length) → tagged[j1 - k].1 = true →
      k ≤ j2 → (hj2 : j2 - k < tagged.length) → tagged[j2 - k].1 = true →
      sumPaysMaskAux M bids' tagged k ≥ M.pay bids' j1 + M.pay bids' j2
  | [], _, _, _, _, _, hj1, _, _, _, _ => by simp at hj1
  | (isFake, _) :: rest, k, j1, j2, hne, hkj1, hj1, ht1, hkj2, hj2, ht2 => by
    unfold sumPaysMaskAux
    by_cases h1 : j1 = k
    · subst h1
      have hf : isFake = true := by simp at ht1; exact ht1
      have hsub2 : j2 - j1 = (j2 - (j1 + 1)) + 1 := by omega
      have hj2' : j2 - (j1 + 1) < rest.length := by simp at hj2; omega
      have ht2' : rest[j2 - (j1 + 1)].1 = true := by simp [hsub2] at ht2; exact ht2
      have hrec := sumPaysMaskAux_ge_one M bids' hnn rest (j1 + 1) j2 (by omega) hj2' ht2'
      rw [hf]; simp; omega
    · by_cases h2 : j2 = k
      · subst h2
        have hf : isFake = true := by simp at ht2; exact ht2
        have hsub1 : j1 - j2 = (j1 - (j2 + 1)) + 1 := by omega
        have hj1' : j1 - (j2 + 1) < rest.length := by simp at hj1; omega
        have ht1' : rest[j1 - (j2 + 1)].1 = true := by simp [hsub1] at ht1; exact ht1
        have hrec := sumPaysMaskAux_ge_one M bids' hnn rest (j2 + 1) j1 (by omega) hj1' ht1'
        rw [hf]; simp; omega
      · have hsub1 : j1 - k = (j1 - (k + 1)) + 1 := by omega
        have hsub2 : j2 - k = (j2 - (k + 1)) + 1 := by omega
        have hj1' : j1 - (k + 1) < rest.length := by simp at hj1; omega
        have hj2' : j2 - (k + 1) < rest.length := by simp at hj2; omega
        have ht1' : rest[j1 - (k + 1)].1 = true := by simp [hsub1] at ht1; exact ht1
        have ht2' : rest[j2 - (k + 1)].1 = true := by simp [hsub2] at ht2; exact ht2
        have hrec := sumPaysMaskAux_ge_two M bids' hnn rest (k + 1) j1 j2 hne (by omega) hj1' ht1' (by omega) hj2' ht2'
        have hhead := hnn k
        cases isFake <;> simp <;> omega

/--
  MAIN THEOREM 4 — UNIVERSAL ARBITRARY-INTERLEAVING / PERMUTATION-CLOSED FNP (`IsFNPPerm`):
  For EVERY `V >= 3`, EVERY valid profile `bids`, EVERY bidder `i`, EVERY permutation of the rivals
  `bids.eraseIdx i`, and EVERY non-empty valid fake list interleaved at ANY positions in the list,
  `mechPinchFull V` prevents strictly profitable false-name manipulation!
  (Works even under first-occurrence tie-breaking when a fake identity ties a rival and is inserted
  BEFORE that rival: the rival stays in the remaining list, so `maxKindExcept` still enforces the
  full rival-derived payment threshold.)
-/
theorem mechPinchFull_isFNPPerm (V : Nat) (hV : V ≥ 3) : IsFNPPerm (mechPinchFull V) := by
  unfold IsFNPPerm
  intro bids hval i hi tagged
  dsimp only
  intro hperm hfne hvalF
  let Rfull := bids.eraseIdx i
  let rivals := (tagged.filter (fun p => !p.1)).map Prod.snd
  let bids' := tagged.map Prod.snd
  let R := toBids Rfull
  let R' := toBids rivals
  let bs' := toBids bids'
  let aO := maxKind Bundle.A R
  let bO := maxKind Bundle.B R
  let abO := maxKind Bundle.AB R
  let tb := bids[i]
  change agentUtil (mechPinchFull V) bids i tb ≥
    (valOfFull tb (anyGotAMask ((mechPinchFull V).alloc bids') tagged)
                  (anyGotBMask ((mechPinchFull V).alloc bids') tagged) : Int) * (1 : Nat)
    - sumPaysMask (mechPinchFull V) tagged
  simp only [Int.ofNat_one, Int.mul_one]
  have hvalR : validProfile V Rfull := validProfile_eraseIdx hval i
  have hvalRiv : validProfile V rivals := fun b hb => hvalR b (hperm.subset hb)
  have hval' : validProfile V bids' := validProfile_tagged tagged hvalRiv hvalF
  have habO_le : abO ≤ V := maxKind_le_V Bundle.AB V Rfull hvalR
  have hpos' := toBids_pos V bids' hval'
  have htrue := mechPinchFull_truthful_util_ge V hV bids hval i hi
  -- Permutation invariance of rival maxima: `maxKind knd R' = maxKind knd R`
  have hpermR : R'.Perm R := hperm.map toBid
  have hmax_perm : ∀ knd, maxKind knd R' = maxKind knd R := fun knd => maxKind_perm knd hpermR
  have haAll_ge : maxKind Bundle.A bs' ≥ aO := by
    dsimp only [aO]; rw [← hmax_perm Bundle.A]; exact maxKind_rivals_le_tagged Bundle.A tagged
  have hbAll_ge : maxKind Bundle.B bs' ≥ bO := by
    dsimp only [bO]; rw [← hmax_perm Bundle.B]; exact maxKind_rivals_le_tagged Bundle.B tagged
  have habAll_ge : maxKind Bundle.AB bs' ≥ abO := by
    dsimp only [abO]; rw [← hmax_perm Bundle.AB]; exact maxKind_rivals_le_tagged Bundle.AB tagged
  have hspA := top2Kind_spec Bundle.A bs' hpos'
  have hspB := top2Kind_spec Bundle.B bs' hpos'
  have hspAB := top2Kind_spec Bundle.AB bs' hpos'
  have hnn : ∀ j, (mechPinchFull V).pay bids' j ≥ 0 := mechPinchFull_pay_nonneg V bids'
  have hsp_nn : sumPaysMask (mechPinchFull V) tagged ≥ 0 :=
    sumPaysMaskAux_nonneg (mechPinchFull V) bids' hnn tagged 0
  have hzero_case : ∀ (gA gB : Bool), valOfFull tb gA gB = 0 →
      agentUtil (mechPinchFull V) bids i tb ≥
        (valOfFull tb gA gB : Int) - sumPaysMask (mechPinchFull V) tagged := by
    intro gA gB hv0; rw [hv0]; have hu := htrue.1; dsimp only [tb] at hu ⊢; omega
  have hlen_bs : bs'.length = tagged.length := by simp [bs', bids', toBids]
  -- If winner `j` is tagged `false` (rival), its bid value `≤ maxKind knd R`
  have hrival_le : ∀ knd (j : Nat) (hj : j < bs'.length) (hj_t : j < tagged.length),
      tagged[j].1 = false → bs'[j].kind = knd → bs'[j].val ≤ maxKind knd R := by
    intro knd j hj hj_t hfal hjk
    rw [← hmax_perm knd]
    have hmem_riv : tagged[j].2 ∈ rivals :=
      List.mem_map.mpr ⟨tagged[j], List.mem_filter.mpr ⟨List.getElem_mem hj_t, by simp [hfal]⟩, rfl⟩
    have hmem_R' : toBid tagged[j].2 ∈ R' := List.mem_map.mpr ⟨tagged[j].2, hmem_riv, rfl⟩
    have hbsj : bs'[j] = toBid tagged[j].2 := by simp [bs', bids', toBids]
    rw [hbsj] at hjk ⊢
    exact maxKind_le_of_mem knd hmem_R' hjk
  -- If winner `j` is tagged `true` (fake), `maxKindExcept knd j bs' 0 ≥ maxKind knd R`
  have hfake_ex : ∀ knd (j : Nat) (hj : j < tagged.length),
      tagged[j].1 = true → maxKindExcept knd j bs' 0 ≥ maxKind knd R := by
    intro knd j hj htr
    rw [← hmax_perm knd]
    apply maxKindExcept_ge_rivals knd j tagged 0
    intro _ _; simp only [Nat.sub_zero]; exact htr
  -- Closing helpers for matching true bundle
  have hclose_A : tb.2.1 = Bundle.A →
      sumPaysMask (mechPinchFull V) tagged ≥ (tauA V aO bO abO : Int) →
      ∀ gA gB, agentUtil (mechPinchFull V) bids i tb ≥
        (valOfFull tb gA gB : Int) - sumPaysMask (mechPinchFull V) tagged := by
    intro hk hpay gA gB
    have hvle : valOfFull tb gA gB ≤ tb.2.2 := by unfold valOfFull toBid valOf; rw [hk]; cases gA <;> simp
    have hu := htrue.2.1 hk
    dsimp only [tb, aO, bO, abO, R, Rfull] at hu hpay hvle ⊢; omega
  have hclose_B : tb.2.1 = Bundle.B →
      sumPaysMask (mechPinchFull V) tagged ≥ (tauB V aO bO abO : Int) →
      ∀ gA gB, agentUtil (mechPinchFull V) bids i tb ≥
        (valOfFull tb gA gB : Int) - sumPaysMask (mechPinchFull V) tagged := by
    intro hk hpay gA gB
    have hvle : valOfFull tb gA gB ≤ tb.2.2 := by unfold valOfFull toBid valOf; rw [hk]; cases gB <;> simp
    have hu := htrue.2.2.1 hk
    dsimp only [tb, aO, bO, abO, R, Rfull] at hu hpay hvle ⊢; omega
  have hclose_AB : tb.2.1 = Bundle.AB →
      sumPaysMask (mechPinchFull V) tagged ≥ (tauAB V aO bO abO : Int) →
      ∀ gA gB, agentUtil (mechPinchFull V) bids i tb ≥
        (valOfFull tb gA gB : Int) - sumPaysMask (mechPinchFull V) tagged := by
    intro hk hpay gA gB
    have hvle : valOfFull tb gA gB ≤ tb.2.2 := by unfold valOfFull toBid valOf; rw [hk]; cases gA <;> cases gB <;> simp
    have hu := htrue.2.2.2 hk
    dsimp only [tb, aO, bO, abO, R, Rfull] at hu hpay hvle ⊢; omega
  have halloc_def : (mechPinchFull V).alloc bids' = (mechPinch V bs').1 := rfl
  have hpay_def : ∀ j, (mechPinchFull V).pay bids' j = ((mechPinch V bs').2.getD j 0 : Int) := fun _ => rfl
  generalize hA_eq : top2Kind Bundle.A bs' = tA
  rcases tA with ⟨a1, ia, a2⟩
  generalize hB_eq : top2Kind Bundle.B bs' = tB
  rcases tB with ⟨b1, ib, b2⟩
  generalize hAB_eq : top2Kind Bundle.AB bs' = tAB
  rcases tAB with ⟨ab1, iab, ab2⟩
  rw [hA_eq] at hspA; rw [hB_eq] at hspB; rw [hAB_eq] at hspAB
  dsimp only at hspA hspB hspAB
  have ha1_ge : a1 ≥ aO := by rw [hspA.2.2.1]; exact haAll_ge
  have hb1_ge : b1 ≥ bO := by rw [hspB.2.2.1]; exact hbAll_ge
  have hab1_ge : ab1 ≥ abO := by rw [hspAB.2.2.1]; exact habAll_ge
  have hF_A := fnp_A_bidder_all_splits V aO bO abO a1 b1 ab1 hV habO_le ha1_ge hb1_ge hab1_ge
  have hF_B := fnp_B_bidder_all_splits V aO bO abO a1 b1 ab1 hV habO_le ha1_ge hb1_ge hab1_ge
  have hF_AB := fnp_AB_bidder_all_splits V aO bO abO a1 b1 ab1 hV habO_le ha1_ge hb1_ge hab1_ge
  by_cases hsp : canSplit V a1 b1 ab1 = true
  · -- Outcome 1: SPLIT
    have ha_eq : (mechPinchFull V).alloc bids' = ⟨ia, ib⟩ := by
      change (mechPinch V bs').1 = _; unfold mechPinch; rw [hA_eq, hB_eq, hAB_eq]; dsimp only; simp only [hsp, ↓reduceIte]
    have hp_eq : ∀ j, j < bs'.length → (mechPinchFull V).pay bids' j =
        ((if some j == ia then max a2 (splitThresh V b1 ab1)
          else if some j == ib then max b2 (splitThresh V a1 ab1) else 0) : Int) := by
      intro j hj; rw [hpay_def]; unfold mechPinch; rw [hA_eq, hB_eq, hAB_eq]; simp only [hsp, ↓reduceIte]
      rw [getD_map_zipIdx _ _ j 0 hj]; simp only [Nat.zero_add]; split <;> (try split) <;> omega
    rw [ha_eq]
    have hsp_parts : a1 > 0 ∧ b1 > 0 ∧ mOf V * b1 > kOf V * ab1 ∧ mOf V * a1 > kOf V * ab1 ∧ a1 + b1 > ab1 := by
      unfold canSplit at hsp; simp at hsp; exact hsp
    cases hia : ia with
    | none => have := hspA.2.1.mpr hia; omega
    | some jA =>
      cases hib : ib with
      | none => have := hspB.2.1.mpr hib; omega
      | some jB =>
        rcases hspA.2.2.2.1 jA hia with ⟨hjA, hkA_j, hvA_j, ha2_ex⟩
        rcases hspB.2.2.2.1 jB hib with ⟨hjB, hkB_j, hvB_j, hb2_ex⟩
        have hjA_t : jA < tagged.length := by omega
        have hjB_t : jB < tagged.length := by omega
        have hneAB : jA ≠ jB := by intro h; subst h; rw [hkA_j] at hkB_j; cases hkB_j
        cases hAfake : tagged[jA].1 with
        | true =>
          cases hBfake : tagged[jB].1 with
          | true =>
            -- BOTH jA and jB are fakes!
            have ha2_ge : a2 ≥ aO := by rw [ha2_ex]; exact hfake_ex Bundle.A jA hjA_t hAfake
            have hb2_ge : b2 ≥ bO := by rw [hb2_ex]; exact hfake_ex Bundle.B jB hjB_t hBfake
            have hpA : (mechPinchFull V).pay bids' jA = (max a2 (splitThresh V b1 ab1) : Int) := by
              rw [hp_eq jA hjA, hia]; simp
            have hpB : (mechPinchFull V).pay bids' jB = (max b2 (splitThresh V a1 ab1) : Int) := by
              rw [hp_eq jB hjB, hia, hib]; simp [Ne.symm hneAB]
            have hsum : sumPaysMask (mechPinchFull V) tagged ≥
                (mechPinchFull V).pay bids' jA + (mechPinchFull V).pay bids' jB :=
              sumPaysMaskAux_ge_two (mechPinchFull V) bids' hnn tagged 0 jA jB hneAB
                (Nat.zero_le _) (by simpa using hjA_t) (by simpa using hAfake)
                (Nat.zero_le _) (by simpa using hjB_t) (by simpa using hBfake)
            rw [hpA, hpB] at hsum
            cases htk : tb.2.1 with
            | A => exact hclose_A htk (by omega) _ _
            | B => exact hclose_B htk (by omega) _ _
            | AB => exact hclose_AB htk (by omega) _ _
          | false =>
            -- ONLY jA is fake (jB is rival -> b1 = bO)
            have hb1_le : b1 ≤ bO := by rw [← hvB_j]; exact hrival_le Bundle.B jB hjB hjB_t hBfake hkB_j
            have hb1_eq : b1 = bO := by omega
            have ha2_ge : a2 ≥ aO := by rw [ha2_ex]; exact hfake_ex Bundle.A jA hjA_t hAfake
            have hpA : (mechPinchFull V).pay bids' jA = (max a2 (splitThresh V b1 ab1) : Int) := by
              rw [hp_eq jA hjA, hia]; simp
            have hsum : sumPaysMask (mechPinchFull V) tagged ≥ (mechPinchFull V).pay bids' jA :=
              sumPaysMaskAux_ge_one (mechPinchFull V) bids' hnn tagged 0 jA
                (Nat.zero_le _) (by simpa using hjA_t) (by simpa using hAfake)
            rw [hpA] at hsum
            have hgB_f : anyGotBMask ⟨some jA, some jB⟩ tagged = false :=
              anyGotBMask_eq_false_of_false _ tagged jB rfl hjB_t hBfake
            cases htk : tb.2.1 with
            | A =>
              have htauA := hF_A.2.2.1 (by omega) (by rw [← hb1_eq]; exact hsp_parts.2.2.1)
              rw [hb1_eq] at hsum
              exact hclose_A htk (by omega) _ _
            | B => exact hzero_case _ _ (by unfold valOfFull toBid valOf; rw [htk, hgB_f]; rfl)
            | AB => exact hzero_case _ _ (by unfold valOfFull toBid valOf; rw [htk, hgB_f]; simp)
        | false =>
          cases hBfake : tagged[jB].1 with
          | true =>
            -- ONLY jB is fake (jA is rival -> a1 = aO)
            have ha1_le : a1 ≤ aO := by rw [← hvA_j]; exact hrival_le Bundle.A jA hjA hjA_t hAfake hkA_j
            have ha1_eq : a1 = aO := by omega
            have hb2_ge : b2 ≥ bO := by rw [hb2_ex]; exact hfake_ex Bundle.B jB hjB_t hBfake
            have hpB : (mechPinchFull V).pay bids' jB = (max b2 (splitThresh V a1 ab1) : Int) := by
              rw [hp_eq jB hjB, hia, hib]; simp [Ne.symm hneAB]
            have hsum : sumPaysMask (mechPinchFull V) tagged ≥ (mechPinchFull V).pay bids' jB :=
              sumPaysMaskAux_ge_one (mechPinchFull V) bids' hnn tagged 0 jB
                (Nat.zero_le _) (by simpa using hjB_t) (by simpa using hBfake)
            rw [hpB] at hsum
            have hgA_f : anyGotAMask ⟨some jA, some jB⟩ tagged = false :=
              anyGotAMask_eq_false_of_false _ tagged jA rfl hjA_t hAfake
            cases htk : tb.2.1 with
            | A => exact hzero_case _ _ (by unfold valOfFull toBid valOf; rw [htk, hgA_f]; rfl)
            | B =>
              have htauB := hF_B.2.2.1 (by omega) (by rw [← ha1_eq]; exact hsp_parts.2.2.2.1)
              rw [ha1_eq] at hsum
              exact hclose_B htk (by omega) _ _
            | AB => exact hzero_case _ _ (by unfold valOfFull toBid valOf; rw [htk, hgA_f]; simp)
          | false =>
            -- NEITHER jA nor jB is fake
            have hgA_f : anyGotAMask ⟨some jA, some jB⟩ tagged = false :=
              anyGotAMask_eq_false_of_false _ tagged jA rfl hjA_t hAfake
            have hgB_f : anyGotBMask ⟨some jA, some jB⟩ tagged = false :=
              anyGotBMask_eq_false_of_false _ tagged jB rfl hjB_t hBfake
            exact hzero_case _ _ (by unfold valOfFull toBid valOf; rw [hgA_f, hgB_f]; cases tb.2.1 <;> rfl)
  · -- Outcome 2: NO SPLIT
    have hnsp : canSplit V a1 b1 ab1 = false := by
      cases h : canSplit V a1 b1 ab1
      · rfl
      · exact absurd h hsp
    by_cases hz : a1 = 0 ∧ b1 = 0 ∧ ab1 = 0
    · have ha_eq : (mechPinchFull V).alloc bids' = ⟨none, none⟩ := by
        change (mechPinch V bs').1 = _; unfold mechPinch; rw [hA_eq, hB_eq, hAB_eq]; dsimp only; rw [hnsp]; simp only [Bool.false_eq_true, ↓reduceIte, hz, and_self]
      rw [ha_eq]
      exact hzero_case _ _ (by unfold anyGotAMask anyGotBMask valOfFull toBid valOf; cases tb.2.1 <;> rfl)
    · by_cases hAwin : a1 ≥ b1 ∧ a1 ≥ ab1
      · -- Single A winner
        have ha_eq : (mechPinchFull V).alloc bids' = ⟨ia, none⟩ := by
          change (mechPinch V bs').1 = _; unfold mechPinch; rw [hA_eq, hB_eq, hAB_eq]; dsimp only; simp only [hnsp, Bool.false_eq_true, ↓reduceIte, hz, hAwin, and_self]
        have hp_eq : ∀ j, j < bs'.length → (mechPinchFull V).pay bids' j =
            ((if some j == ia then max a2 (max b1 ab1) else 0) : Int) := by
          intro j hj; rw [hpay_def]; unfold mechPinch; rw [hA_eq, hB_eq, hAB_eq]; simp only [hnsp, Bool.false_eq_true, ↓reduceIte, hz, hAwin, and_self]
          rw [getD_map_zipIdx _ _ j 0 hj]; simp only [Nat.zero_add]; split <;> omega
        rw [ha_eq]
        cases hia : ia with
        | none => exact hzero_case _ _ (by unfold anyGotAMask anyGotBMask valOfFull toBid valOf; cases tb.2.1 <;> rfl)
        | some jA =>
          rcases hspA.2.2.2.1 jA hia with ⟨hjA, _, _, ha2_ex⟩
          have hjA_t : jA < tagged.length := by omega
          cases hAfake : tagged[jA].1 with
          | true =>
            have ha2_ge : a2 ≥ aO := by rw [ha2_ex]; exact hfake_ex Bundle.A jA hjA_t hAfake
            have hpA : (mechPinchFull V).pay bids' jA = (max a2 (max b1 ab1) : Int) := by
              rw [hp_eq jA hjA, hia]; simp
            have hsum : sumPaysMask (mechPinchFull V) tagged ≥ (mechPinchFull V).pay bids' jA :=
              sumPaysMaskAux_ge_one (mechPinchFull V) bids' hnn tagged 0 jA
                (Nat.zero_le _) (by simpa using hjA_t) (by simpa using hAfake)
            rw [hpA] at hsum
            cases htk : tb.2.1 with
            | A => exact hclose_A htk (by have := hF_A.1; omega) _ _
            | B => exact hzero_case _ _ (by unfold anyGotBMask valOfFull toBid valOf; rw [htk]; rfl)
            | AB => exact hzero_case _ _ (by unfold anyGotBMask valOfFull toBid valOf; rw [htk]; simp)
          | false =>
            have hgA_f : anyGotAMask ⟨some jA, none⟩ tagged = false :=
              anyGotAMask_eq_false_of_false _ tagged jA rfl hjA_t hAfake
            exact hzero_case _ _ (by unfold anyGotBMask valOfFull toBid valOf; rw [hgA_f]; cases tb.2.1 <;> rfl)
      · by_cases hBwin : b1 ≥ a1 ∧ b1 ≥ ab1
        · -- Single B winner
          have ha_eq : (mechPinchFull V).alloc bids' = ⟨none, ib⟩ := by
            change (mechPinch V bs').1 = _; unfold mechPinch; rw [hA_eq, hB_eq, hAB_eq]; dsimp only; simp only [hnsp, Bool.false_eq_true, ↓reduceIte, hz, hAwin, hBwin, and_self]
          have hp_eq : ∀ j, j < bs'.length → (mechPinchFull V).pay bids' j =
              ((if some j == ib then max b2 (max a1 ab1) else 0) : Int) := by
            intro j hj; rw [hpay_def]; unfold mechPinch; rw [hA_eq, hB_eq, hAB_eq]; simp only [hnsp, Bool.false_eq_true, ↓reduceIte, hz, hAwin, hBwin, and_self]
            rw [getD_map_zipIdx _ _ j 0 hj]; simp only [Nat.zero_add]; split <;> omega
          rw [ha_eq]
          cases hib : ib with
          | none => exact hzero_case _ _ (by unfold anyGotAMask anyGotBMask valOfFull toBid valOf; cases tb.2.1 <;> rfl)
          | some jB =>
            rcases hspB.2.2.2.1 jB hib with ⟨hjB, _, _, hb2_ex⟩
            have hjB_t : jB < tagged.length := by omega
            cases hBfake : tagged[jB].1 with
            | true =>
              have hb2_ge : b2 ≥ bO := by rw [hb2_ex]; exact hfake_ex Bundle.B jB hjB_t hBfake
              have hpB : (mechPinchFull V).pay bids' jB = (max b2 (max a1 ab1) : Int) := by
                rw [hp_eq jB hjB, hib]; simp
              have hsum : sumPaysMask (mechPinchFull V) tagged ≥ (mechPinchFull V).pay bids' jB :=
                sumPaysMaskAux_ge_one (mechPinchFull V) bids' hnn tagged 0 jB
                  (Nat.zero_le _) (by simpa using hjB_t) (by simpa using hBfake)
              rw [hpB] at hsum
              cases htk : tb.2.1 with
              | A => exact hzero_case _ _ (by unfold anyGotAMask valOfFull toBid valOf; rw [htk]; rfl)
              | B => exact hclose_B htk (by have := hF_B.1; omega) _ _
              | AB => exact hzero_case _ _ (by unfold anyGotAMask valOfFull toBid valOf; rw [htk]; simp)
            | false =>
              have hgB_f : anyGotBMask ⟨none, some jB⟩ tagged = false :=
                anyGotBMask_eq_false_of_false _ tagged jB rfl hjB_t hBfake
              exact hzero_case _ _ (by unfold anyGotAMask valOfFull toBid valOf; rw [hgB_f]; cases tb.2.1 <;> rfl)
        · -- Single AB winner
          have ha_eq : (mechPinchFull V).alloc bids' = ⟨iab, iab⟩ := by
            change (mechPinch V bs').1 = _; unfold mechPinch; rw [hA_eq, hB_eq, hAB_eq]; dsimp only; simp only [hnsp, Bool.false_eq_true, ↓reduceIte, hz, hAwin, hBwin]
          have hp_eq : ∀ j, j < bs'.length → (mechPinchFull V).pay bids' j =
              ((if some j == iab then tauAB V a1 b1 ab2 else 0) : Int) := by
            intro j hj; rw [hpay_def]; unfold mechPinch; rw [hA_eq, hB_eq, hAB_eq]; simp only [hnsp, Bool.false_eq_true, ↓reduceIte, hz, hAwin, hBwin]
            rw [getD_map_zipIdx _ _ j 0 hj]; simp only [Nat.zero_add]; split <;> omega
          rw [ha_eq]
          cases hiab : iab with
          | none => exact hzero_case _ _ (by unfold anyGotAMask anyGotBMask valOfFull toBid valOf; cases tb.2.1 <;> rfl)
          | some jAB =>
            rcases hspAB.2.2.2.1 jAB hiab with ⟨hjAB, _, _, hab2_ex⟩
            have hjAB_t : jAB < tagged.length := by omega
            cases hABfake : tagged[jAB].1 with
            | true =>
              have hab2_ge : ab2 ≥ abO := by rw [hab2_ex]; exact hfake_ex Bundle.AB jAB hjAB_t hABfake
              have htab_mono : tauAB V a1 b1 ab2 ≥ tauAB V a1 b1 abO := by unfold tauAB; omega
              have hpAB : (mechPinchFull V).pay bids' jAB = (tauAB V a1 b1 ab2 : Int) := by
                rw [hp_eq jAB hjAB, hiab]; simp
              have hsum : sumPaysMask (mechPinchFull V) tagged ≥ (mechPinchFull V).pay bids' jAB :=
                sumPaysMaskAux_ge_one (mechPinchFull V) bids' hnn tagged 0 jAB
                  (Nat.zero_le _) (by simpa using hjAB_t) (by simpa using hABfake)
              rw [hpAB] at hsum
              cases htk : tb.2.1 with
              | A => exact hclose_A htk (by have := hF_A.2.1; omega) _ _
              | B => exact hclose_B htk (by have := hF_B.2.1; omega) _ _
              | AB => exact hclose_AB htk (by have := hF_AB.1; omega) _ _
            | false =>
              have hgA_f : anyGotAMask ⟨some jAB, some jAB⟩ tagged = false :=
                anyGotAMask_eq_false_of_false _ tagged jAB rfl hjAB_t hABfake
              have hgB_f : anyGotBMask ⟨some jAB, some jAB⟩ tagged = false :=
                anyGotBMask_eq_false_of_false _ tagged jAB rfl hjAB_t hABfake
              exact hzero_case _ _ (by unfold valOfFull toBid valOf; rw [hgA_f, hgB_f]; cases tb.2.1 <;> rfl)

/--
  STRENGTHENED MAIN THEOREM 2B — `mechPinchFull V` SATISFIES `IsFNPPerm` AS WELL AS
  `IsNPT`, `IsIR`, `IsDSIC`, `IsFNP`, AND EXACT STAIRCASE TIGHTNESS!
-/
theorem mechPinch_is_full_fnp_perm_tight (V : Nat) (hV : V ≥ 3) :
    IsNPT (mechPinchFull V) ∧
    IsIR (mechPinchFull V) ∧
    IsDSIC (mechPinchFull V) ∧
    IsFNPPerm (mechPinchFull V) ∧
    IsFNP (mechPinchFull V) ∧
    (∀ bids, validProfile V bids →
      totalWelfare (mechPinchFull V) bids * (3 * kOf V + 1) ≥ optWelfare bids * (2 * kOf V + 1)) ∧
    (∃ bids, validProfile V bids ∧ optWelfare bids > 0 ∧
      totalWelfare (mechPinchFull V) bids * (3 * kOf V + 1) = optWelfare bids * (2 * kOf V + 1)) :=
  ⟨mechPinchFull_npt V, mechPinchFull_ir V hV, mechPinchFull_dsic V hV,
   mechPinchFull_isFNPPerm V hV, IsFNPPerm_implies_IsFNP _ (mechPinchFull_isFNPPerm V hV),
   mechPinchFull_efficiency V hV,
   ⟨[(0, Bundle.AB, mOf V), (1, Bundle.B, kOf V), (2, Bundle.A, mOf V)], mechPinchFull_tight_witness V hV⟩⟩

/--
  NON-VACUITY WITNESS WITH DISTINCT `BidderId`s AND INTERLEAVED FAKE INSERTION:
  Concrete `V = 3` profile `[(100, AB, 3), (200, B, 2), (300, A, 2)]` with strictly distinct
  `BidderId`s `{100, 200, 300}`, welfare `4 = optWelfare`, payments `[0, 2, 2]`, and an explicit
  interleaved split of bidder `100` into `[(901, A, 3), (902, B, 3)]` placed BEFORE and BETWEEN
  rivals `{200, 300}` yielding utility `-1 ≤ 0`.
-/
theorem non_vacuity_distinct_bidderIds :
    let P : List FullBid := [(100, Bundle.AB, 3), (200, Bundle.B, 2), (300, Bundle.A, 2)]
    let tagged : List (Bool × FullBid) :=
      [(true, (901, Bundle.A, 3)), (false, (200, Bundle.B, 2)),
       (true, (902, Bundle.B, 3)), (false, (300, Bundle.A, 2))]
    validProfile 3 P ∧
    ((P.map Prod.fst).Pairwise (· ≠ ·)) ∧
    totalWelfare (mechPinchFull 3) P = 4 ∧
    optWelfare P = 4 ∧
    (mechPinchFull 3).pay P 0 = 0 ∧
    (mechPinchFull 3).pay P 1 = 2 ∧
    (mechPinchFull 3).pay P 2 = 2 ∧
    ((tagged.filter (fun p => !p.1)).map Prod.snd).Perm (P.eraseIdx 0) ∧
    agentUtil (mechPinchFull 3) P 0 P[0] = 0 ∧
    ((valOfFull P[0] (anyGotAMask ((mechPinchFull 3).alloc (tagged.map Prod.snd)) tagged)
                     (anyGotBMask ((mechPinchFull 3).alloc (tagged.map Prod.snd)) tagged) : Int)
      - sumPaysMask (mechPinchFull 3) tagged) = -1 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact validProfile_cons ⟨by decide, by decide⟩ (validProfile_cons ⟨by decide, by decide⟩ (validProfile_cons ⟨by decide, by decide⟩ validProfile_nil))
  · decide
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · exact List.Perm.refl _
  · rfl
  · rfl

end FNPStaircase

-- ============================================================================
-- 9. ZERO-TRUST AXIOM AUDIT (STANDARD LEAN 4 KERNEL AXIOMS ONLY)
-- ============================================================================
#print axioms FNPStaircase.full_impossibility_forall_mech
#print axioms FNPStaircase.mechPinch_is_full_fnp_tight
#print axioms FNPStaircase.mechPinchFull_isFNPPerm
#print axioms FNPStaircase.mechPinch_is_full_fnp_perm_tight
#print axioms FNPStaircase.IsFNPPerm_implies_IsFNP
#print axioms FNPStaircase.non_vacuity_distinct_bidderIds
#print axioms FNPStaircase.ceil_half_eq_pinch_thresh
#print axioms FNPStaircase.iwasaki2010_gap_identity
