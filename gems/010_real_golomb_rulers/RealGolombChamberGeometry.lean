/-
  RealGolombChamberGeometry.lean
  Attribution: Drillable (AI-Assisted Research Report)
  Self-contained `Init`-only Lean 4.34.0 kernel formalization for Real Golomb Rulers (PRF-010):
    - Section 1 (lines 22-319): Exact Rational Arithmetic (`Q`), Common Denominators, and Divisibility Predicates
    - Section 2 (lines 320-429): Real 1-Separated Golomb Rulers (`IsRuler`), Polyhedral Chambers (`InChamber`), and `UniqueChamberOpt`
    - Section 3 (lines 430-673): Theorem 1 (Universal Chamber-Doubling Lifting) and Iterated Lifting
    - Section 4 (lines 674-1598): Kernel-Verified Linear Combination Engine (`FixedCert` and `BlockCert` Soundness)
    - Section 5 (lines 1599-2144): Lemma 2 (Cross-Bridge Separation & Block-Gluing Dual Uniqueness)
    - Section 6 (lines 2144-3830): Lemma 3 (Universal Block-Decoupling), Chamber LP Vertex Attainment (`exists_chamber_min`),
                                   and Theorem 3 (Pruned-Ruler & Erdos-Turan Quadratic Families with Unconditional Minimizer Attainment)
    - Section 7 (lines 3831-4894): Certified Base Witnesses (`OGR_4`, `OGR_5`, `P_7`, `P_8^(3)`, `P_8^(2)`), Corollaries 1.1-1.2,
                                   All 6 Certified Amplifier Blocks (`B8_3`, `B11_7`, `B13_2`, `B14_3`, `B13_5`, `B15_7`),
                                   and Theorem 2 (Exponential Denominator `7^((n-4)/11)`, Smooth `2^a 3^b 5^c 7^d`, Nathanson Obstruction)

  Zero Mathlib, zero `sorry`, zero `admit`, zero `native_decide`, zero `ofReduceBool`,
  zero custom axioms, zero warnings. Standard axioms only: `{propext, Classical.choice, Quot.sound}`.
-/

namespace RealGolombChamberGeometry

/-! ### Section 1: Exact Rational Arithmetic (`Q`) and Common Denominators -/

/-- Exact integer absolute value. -/
def iabs (x : Int) : Int := if 0 ≤ x then x else -x

theorem iabs_nonneg (x : Int) : 0 ≤ iabs x := by
  unfold iabs; split <;> omega

theorem iabs_neg (x : Int) : iabs (-x) = iabs x := by
  unfold iabs; split <;> split <;> omega

theorem iabs_of_nonneg {x : Int} (h : 0 ≤ x) : iabs x = x := by
  unfold iabs; simp [h]

theorem iabs_mul_nonneg {x : Int} {d : Int} (hd : 0 ≤ d) : iabs (x * d) = iabs x * d := by
  unfold iabs
  by_cases hx : 0 ≤ x
  · have hxd : 0 ≤ x * d := Int.mul_nonneg hx hd
    simp [hx, hxd]
  · have hx' : x < 0 := by omega
    by_cases hd0 : d = 0
    · subst hd0; simp
    · have hd' : 0 < d := by omega
      have hxd : x * d < 0 := Int.mul_neg_of_neg_of_pos hx' hd'
      have hnot : ¬ (0 ≤ x * d) := by omega
      simp [hx, hnot, Int.neg_mul]

/-- Exact unnormalized rational number `num / den` with positive denominator `den > 0`. -/
structure Q where
  num : Int
  den : Nat
  den_pos : 0 < den

def qZero : Q := ⟨0, 1, by omega⟩
def qOne : Q := ⟨1, 1, by omega⟩
def qOfInt (z : Int) : Q := ⟨z, 1, by omega⟩

def qAdd (a b : Q) : Q :=
  ⟨a.num * (b.den : Int) + b.num * (a.den : Int), a.den * b.den, Nat.mul_pos a.den_pos b.den_pos⟩

def qNeg (a : Q) : Q :=
  ⟨-a.num, a.den, a.den_pos⟩

def qSub (a b : Q) : Q :=
  ⟨a.num * (b.den : Int) - b.num * (a.den : Int), a.den * b.den, Nat.mul_pos a.den_pos b.den_pos⟩

def qMul (a b : Q) : Q :=
  ⟨a.num * b.num, a.den * b.den, Nat.mul_pos a.den_pos b.den_pos⟩

def qAbs (a : Q) : Q :=
  ⟨iabs a.num, a.den, a.den_pos⟩

def qEq (a b : Q) : Prop := a.num * (b.den : Int) = b.num * (a.den : Int)
def qLe (a b : Q) : Prop := a.num * (b.den : Int) ≤ b.num * (a.den : Int)
def qLt (a b : Q) : Prop := a.num * (b.den : Int) < b.num * (a.den : Int)

/-- `a` represents an integer. -/
def qIsInt (a : Q) : Prop := ∃ z : Int, qEq a (qOfInt z)

/-- Every denominator representation of `a` is divisible by `q` (equivalently `q ∣ redDen(a)`). -/
def qDenDivBy (q : Nat) (a : Q) : Prop :=
  ∀ (p : Int) (d : Nat) (hd : 0 < d), qEq a ⟨p, d, hd⟩ → q ∣ d

/-- `D` is the exact reduced positive denominator of `a`. -/
def qExactRedDen (a : Q) (D : Nat) : Prop :=
  ∃ (hD : 0 < D) (p : Int), qEq a ⟨p, D, hD⟩ ∧ Int.gcd p (D : Int) = 1

theorem q_den_int_pos (a : Q) : (0 : Int) < (a.den : Int) := by
  have := a.den_pos; omega

theorem qEq_refl (a : Q) : qEq a a := rfl

theorem qEq_symm {a b : Q} (h : qEq a b) : qEq b a := h.symm

theorem qEq_trans {a b c : Q} (hab : qEq a b) (hbc : qEq b c) : qEq a c := by
  unfold qEq at *
  have hb : (0 : Int) < (b.den : Int) := q_den_int_pos b
  have h1 : a.num * (c.den : Int) * (b.den : Int) = b.num * (a.den : Int) * (c.den : Int) := by
    calc a.num * (c.den : Int) * (b.den : Int)
        = (a.num * (b.den : Int)) * (c.den : Int) := by rw [Int.mul_right_comm]
      _ = (b.num * (a.den : Int)) * (c.den : Int) := by rw [hab]
  have h2 : c.num * (a.den : Int) * (b.den : Int) = b.num * (a.den : Int) * (c.den : Int) := by
    calc c.num * (a.den : Int) * (b.den : Int)
        = (c.num * (b.den : Int)) * (a.den : Int) := by rw [Int.mul_right_comm]
      _ = (b.num * (c.den : Int)) * (a.den : Int) := by rw [hbc]
      _ = (b.num * (a.den : Int)) * (c.den : Int) := by rw [Int.mul_right_comm]
  have h3 : a.num * (c.den : Int) * (b.den : Int) = c.num * (a.den : Int) * (b.den : Int) := by
    rw [h1, h2]
  exact Int.eq_of_mul_eq_mul_right (by omega) h3

theorem qLe_refl (a : Q) : qLe a a := Int.le_refl _

theorem qLe_of_qEq {a b : Q} (h : qEq a b) : qLe a b := by
  unfold qLe qEq at *; omega

theorem qLe_antisymm {a b : Q} (h1 : qLe a b) (h2 : qLe b a) : qEq a b := by
  unfold qLe qEq at *; omega

theorem qLe_trans {a b c : Q} (hab : qLe a b) (hbc : qLe b c) : qLe a c := by
  unfold qLe at *
  have ha : (0 : Int) < (a.den : Int) := q_den_int_pos a
  have hb : (0 : Int) < (b.den : Int) := q_den_int_pos b
  have hc : (0 : Int) < (c.den : Int) := q_den_int_pos c
  have h1 : a.num * (b.den : Int) * (c.den : Int) ≤ b.num * (a.den : Int) * (c.den : Int) :=
    Int.mul_le_mul_of_nonneg_right hab (by omega)
  have h2 : b.num * (c.den : Int) * (a.den : Int) ≤ c.num * (b.den : Int) * (a.den : Int) :=
    Int.mul_le_mul_of_nonneg_right hbc (by omega)
  have h3 : a.num * (c.den : Int) * (b.den : Int) ≤ c.num * (a.den : Int) * (b.den : Int) := by
    have e1 : a.num * (c.den : Int) * (b.den : Int) = a.num * (b.den : Int) * (c.den : Int) := Int.mul_right_comm _ _ _
    have e2 : b.num * (a.den : Int) * (c.den : Int) = b.num * (c.den : Int) * (a.den : Int) := Int.mul_right_comm _ _ _
    have e3 : c.num * (b.den : Int) * (a.den : Int) = c.num * (a.den : Int) * (b.den : Int) := Int.mul_right_comm _ _ _
    omega
  exact Int.le_of_mul_le_mul_right h3 hb

theorem qLt_of_qLt_of_qLe {a b c : Q} (hab : qLt a b) (hbc : qLe b c) : qLt a c := by
  unfold qLt qLe at *
  have ha : (0 : Int) < (a.den : Int) := q_den_int_pos a
  have hb : (0 : Int) < (b.den : Int) := q_den_int_pos b
  have hc : (0 : Int) < (c.den : Int) := q_den_int_pos c
  have h1 : a.num * (b.den : Int) * (c.den : Int) < b.num * (a.den : Int) * (c.den : Int) :=
    Int.mul_lt_mul_of_pos_right hab hc
  have h2 : b.num * (c.den : Int) * (a.den : Int) ≤ c.num * (b.den : Int) * (a.den : Int) :=
    Int.mul_le_mul_of_nonneg_right hbc (by omega)
  have h3 : a.num * (c.den : Int) * (b.den : Int) < c.num * (a.den : Int) * (b.den : Int) := by
    have e1 : a.num * (c.den : Int) * (b.den : Int) = a.num * (b.den : Int) * (c.den : Int) := Int.mul_right_comm _ _ _
    have e2 : b.num * (a.den : Int) * (c.den : Int) = b.num * (c.den : Int) * (a.den : Int) := Int.mul_right_comm _ _ _
    have e3 : c.num * (b.den : Int) * (a.den : Int) = c.num * (a.den : Int) * (b.den : Int) := Int.mul_right_comm _ _ _
    omega
  exact Int.lt_of_mul_lt_mul_right h3 (by omega)

theorem qLe_of_qLt {a b : Q} (h : qLt a b) : qLe a b := by
  unfold qLe qLt at *; omega

theorem qEq_congr_qLe {a a' b b' : Q} (ha : qEq a a') (hb : qEq b b') (h : qLe a b) : qLe a' b' :=
  qLe_trans (qLe_of_qEq (qEq_symm ha)) (qLe_trans h (qLe_of_qEq hb))

theorem qEq_congr_qLt {a a' b b' : Q} (ha : qEq a a') (hb : qEq b b') (h : qLt a b) : qLt a' b' := by
  have h1 : qLt a b' := qLt_of_qLt_of_qLe h (qLe_of_qEq hb)
  unfold qLt qEq at *
  have ha' : (0 : Int) < (a.den : Int) := q_den_int_pos a
  have hb' : (0 : Int) < (b'.den : Int) := q_den_int_pos b'
  have h2 : a'.num * (a.den : Int) * (b'.den : Int) = a.num * (a'.den : Int) * (b'.den : Int) := by
    rw [ha]
  have h3 : a.num * (b'.den : Int) * (a'.den : Int) < b'.num * (a.den : Int) * (a'.den : Int) :=
    Int.mul_lt_mul_of_pos_right h1 (q_den_int_pos a')
  have h4 : a'.num * (b'.den : Int) * (a.den : Int) < b'.num * (a'.den : Int) * (a.den : Int) := by
    have e1 : a'.num * (b'.den : Int) * (a.den : Int) = a'.num * (a.den : Int) * (b'.den : Int) := Int.mul_right_comm _ _ _
    have e2 : a.num * (a'.den : Int) * (b'.den : Int) = a.num * (b'.den : Int) * (a'.den : Int) := Int.mul_right_comm _ _ _
    have e3 : b'.num * (a.den : Int) * (a'.den : Int) = b'.num * (a'.den : Int) * (a.den : Int) := Int.mul_right_comm _ _ _
    omega
  exact Int.lt_of_mul_lt_mul_right h4 (by omega)

/-- Product of denominators `y 0, ..., y (n-1)` is strictly positive. -/
def prodDen (y : Nat → Q) : Nat → Nat
  | 0 => 1
  | k + 1 => prodDen y k * (y k).den

theorem prodDen_pos (y : Nat → Q) : ∀ k, 0 < prodDen y k
  | 0 => by simp [prodDen]
  | k + 1 => Nat.mul_pos (prodDen_pos y k) (y k).den_pos

theorem dvd_prodDen (y : Nat → Q) : ∀ k i, i < k → (y i).den ∣ prodDen y k
  | 0, _, hi => by omega
  | k + 1, i, hi => by
    unfold prodDen
    by_cases h : i = k
    · subst h; exact Nat.dvd_mul_left _ _
    · exact Nat.dvd_trans (dvd_prodDen y k i (by omega)) (Nat.dvd_mul_right _ _)

/-- Every finite family of `n` rationals shares a single positive common denominator `M`. -/
theorem exists_common_den (n : Nat) (y : Nat → Q) :
    ∃ (M : Nat) (hM : 0 < M) (z : Nat → Int),
      ∀ i, i < n → qEq (y i) ⟨z i, M, hM⟩ := by
  let M := prodDen y n
  have hM : 0 < M := prodDen_pos y n
  refine ⟨M, hM, fun i => (y i).num * ((M / (y i).den : Nat) : Int), ?_⟩
  intro i hi
  have hdvd : (y i).den ∣ M := dvd_prodDen y n i hi
  have hmul : (M / (y i).den) * (y i).den = M := Nat.div_mul_cancel hdvd
  unfold qEq
  simp only
  have hmulI : ((M / (y i).den : Nat) : Int) * ((y i).den : Int) = (M : Int) := by
    exact_mod_cast hmul
  calc (y i).num * (M : Int)
      = (y i).num * (((M / (y i).den : Nat) : Int) * ((y i).den : Int)) := by rw [hmulI]
    _ = (y i).num * ((M / (y i).den : Nat) : Int) * ((y i).den : Int) := by rw [Int.mul_assoc]

/-- Common-denominator helpers translating `Q` operations directly into `Int` arithmetic. -/
theorem qEq_same_den {M : Nat} {hM : 0 < M} {a b : Int} :
    qEq ⟨a, M, hM⟩ ⟨b, M, hM⟩ ↔ a = b := by
  unfold qEq
  have hMI : (M : Int) ≠ 0 := by omega
  constructor
  · intro h; exact Int.eq_of_mul_eq_mul_right hMI h
  · intro h; rw [h]

theorem qLe_same_den {M : Nat} {hM : 0 < M} {a b : Int} :
    qLe ⟨a, M, hM⟩ ⟨b, M, hM⟩ ↔ a ≤ b := by
  unfold qLe
  have hMI : (0 : Int) < (M : Int) := by omega
  constructor
  · intro h; exact Int.le_of_mul_le_mul_right h hMI
  · intro h; exact Int.mul_le_mul_of_nonneg_right h (by omega)

theorem qLt_same_den {M : Nat} {hM : 0 < M} {a b : Int} :
    qLt ⟨a, M, hM⟩ ⟨b, M, hM⟩ ↔ a < b := by
  unfold qLt
  have hMI : (0 : Int) < (M : Int) := by omega
  constructor
  · intro h; exact Int.lt_of_mul_lt_mul_right h (by omega)
  · intro h; exact Int.mul_lt_mul_of_pos_right h hMI

theorem qSub_same_den {M : Nat} {hM : 0 < M} {a b : Int} :
    qEq (qSub ⟨a, M, hM⟩ ⟨b, M, hM⟩) ⟨a - b, M, hM⟩ := by
  unfold qEq qSub
  simp only [Int.natCast_mul]
  rw [Int.sub_mul, Int.sub_mul, Int.mul_assoc, Int.mul_assoc]

theorem qAdd_same_den {M : Nat} {hM : 0 < M} {a b : Int} :
    qEq (qAdd ⟨a, M, hM⟩ ⟨b, M, hM⟩) ⟨a + b, M, hM⟩ := by
  unfold qEq qAdd
  simp only [Int.natCast_mul]
  rw [Int.add_mul, Int.add_mul, Int.mul_assoc, Int.mul_assoc]

theorem qAbs_same_den {M : Nat} {hM : 0 < M} {a : Int} :
    qAbs ⟨a, M, hM⟩ = ⟨iabs a, M, hM⟩ := rfl

theorem qOne_same_den {M : Nat} (hM : 0 < M) :
    qEq qOne ⟨(M : Int), M, hM⟩ := by
  unfold qEq qOne; simp

theorem qZero_same_den {M : Nat} (hM : 0 < M) :
    qEq qZero ⟨0, M, hM⟩ := by
  unfold qEq qZero; simp

theorem qEq_add {a a' b b' : Q} (ha : qEq a a') (hb : qEq b b') :
    qEq (qAdd a b) (qAdd a' b') := by
  unfold qEq qAdd at *
  simp only [Int.natCast_mul]
  rw [Int.add_mul, Int.add_mul]
  have h1 : a.num * (b.den : Int) * ((a'.den : Int) * (b'.den : Int)) =
            a'.num * (b'.den : Int) * ((a.den : Int) * (b.den : Int)) := by
    calc a.num * (b.den : Int) * ((a'.den : Int) * (b'.den : Int))
        = (a.num * (a'.den : Int)) * ((b.den : Int) * (b'.den : Int)) := by
            rw [Int.mul_assoc, Int.mul_left_comm (b.den : Int), ← Int.mul_assoc]
      _ = (a'.num * (a.den : Int)) * ((b.den : Int) * (b'.den : Int)) := by rw [ha]
      _ = a'.num * (b'.den : Int) * ((a.den : Int) * (b.den : Int)) := by
            rw [Int.mul_assoc, Int.mul_comm (b.den : Int) (b'.den : Int), Int.mul_left_comm (a.den : Int), ← Int.mul_assoc]
  have h2 : b.num * (a.den : Int) * ((a'.den : Int) * (b'.den : Int)) =
            b'.num * (a'.den : Int) * ((a.den : Int) * (b.den : Int)) := by
    calc b.num * (a.den : Int) * ((a'.den : Int) * (b'.den : Int))
        = (b.num * (b'.den : Int)) * ((a.den : Int) * (a'.den : Int)) := by
            rw [Int.mul_assoc, Int.mul_comm (a'.den : Int) (b'.den : Int), Int.mul_left_comm (a.den : Int), ← Int.mul_assoc]
      _ = (b'.num * (b.den : Int)) * ((a.den : Int) * (a'.den : Int)) := by rw [hb]
      _ = b'.num * (a'.den : Int) * ((a.den : Int) * (b.den : Int)) := by
            rw [Int.mul_assoc, Int.mul_comm (a.den : Int) (a'.den : Int), Int.mul_left_comm (b.den : Int), ← Int.mul_assoc, Int.mul_comm (b.den : Int) (a.den : Int)]
  rw [h1, h2]

theorem qEq_sub {a a' b b' : Q} (ha : qEq a a') (hb : qEq b b') :
    qEq (qSub a b) (qSub a' b') := by
  unfold qEq qSub at *
  simp only [Int.natCast_mul]
  rw [Int.sub_mul, Int.sub_mul]
  have h1 : a.num * (b.den : Int) * ((a'.den : Int) * (b'.den : Int)) =
            a'.num * (b'.den : Int) * ((a.den : Int) * (b.den : Int)) := by
    calc a.num * (b.den : Int) * ((a'.den : Int) * (b'.den : Int))
        = (a.num * (a'.den : Int)) * ((b.den : Int) * (b'.den : Int)) := by
            rw [Int.mul_assoc, Int.mul_left_comm (b.den : Int), ← Int.mul_assoc]
      _ = (a'.num * (a.den : Int)) * ((b.den : Int) * (b'.den : Int)) := by rw [ha]
      _ = a'.num * (b'.den : Int) * ((a.den : Int) * (b.den : Int)) := by
            rw [Int.mul_assoc, Int.mul_comm (b.den : Int) (b'.den : Int), Int.mul_left_comm (a.den : Int), ← Int.mul_assoc]
  have h2 : b.num * (a.den : Int) * ((a'.den : Int) * (b'.den : Int)) =
            b'.num * (a'.den : Int) * ((a.den : Int) * (b.den : Int)) := by
    calc b.num * (a.den : Int) * ((a'.den : Int) * (b'.den : Int))
        = (b.num * (b'.den : Int)) * ((a.den : Int) * (a'.den : Int)) := by
            rw [Int.mul_assoc, Int.mul_comm (a'.den : Int) (b'.den : Int), Int.mul_left_comm (a.den : Int), ← Int.mul_assoc]
      _ = (b'.num * (b.den : Int)) * ((a.den : Int) * (a'.den : Int)) := by rw [hb]
      _ = b'.num * (a'.den : Int) * ((a.den : Int) * (b.den : Int)) := by
            rw [Int.mul_assoc, Int.mul_comm (a.den : Int) (a'.den : Int), Int.mul_left_comm (b.den : Int), ← Int.mul_assoc, Int.mul_comm (b.den : Int) (a.den : Int)]
  rw [h1, h2]

theorem qEq_abs {a a' : Q} (ha : qEq a a') : qEq (qAbs a) (qAbs a') := by
  unfold qEq qAbs at *
  have h1 : (0 : Int) ≤ (a'.den : Int) := by have := a'.den_pos; omega
  have h2 : (0 : Int) ≤ (a.den : Int) := by have := a.den_pos; omega
  rw [← iabs_mul_nonneg h1, ← iabs_mul_nonneg h2, ha]

theorem qEq_mul {a a' b b' : Q} (ha : qEq a a') (hb : qEq b b') :
    qEq (qMul a b) (qMul a' b') := by
  unfold qEq qMul at *
  simp only [Int.natCast_mul]
  calc a.num * b.num * ((a'.den : Int) * (b'.den : Int))
      = (a.num * (a'.den : Int)) * (b.num * (b'.den : Int)) := by
          rw [Int.mul_assoc, Int.mul_left_comm b.num, ← Int.mul_assoc]
    _ = (a'.num * (a.den : Int)) * (b'.num * (b.den : Int)) := by rw [ha, hb]
    _ = a'.num * b'.num * ((a.den : Int) * (b.den : Int)) := by
          rw [Int.mul_assoc, Int.mul_left_comm (a.den : Int), ← Int.mul_assoc]

/-! ### Section 2: Real 1-Separated Golomb Rulers, Polyhedral Chambers, and Uniqueness -/

/-- Notik Definition 1: normalized real 1-separated Golomb ruler with `n` marks over `Q`. -/
def IsRuler (n : Nat) (x : Nat → Q) : Prop :=
  qEq (x 0) qZero ∧
  (∀ i j, i < j → j < n → qLe qOne (qSub (x j) (x i))) ∧
  (∀ i j u v, i < j → j < n → u < v → v < n → (i ≠ u ∨ j ≠ v) →
    qLe qOne (qAbs (qSub (qSub (x j) (x i)) (qSub (x v) (x u)))))

/-- Polyhedral chamber `C(x)`: `y` is a valid ruler whose pairwise differences obey the same
    strict total ordering as `x`, with unit separation between ordered differences. -/
def InChamber (n : Nat) (x y : Nat → Q) : Prop :=
  IsRuler n y ∧
  ∀ i j u v, i < j → j < n → u < v → v < n →
    qLt (qSub (x j) (x i)) (qSub (x v) (x u)) →
    qLe qOne (qSub (qSub (y v) (y u)) (qSub (y j) (y i)))

/-- `x` is the unique shortest point of its polyhedral chamber `C(x)`. -/
def UniqueChamberOpt (n : Nat) (x : Nat → Q) : Prop :=
  IsRuler n x ∧
  ∀ y, InChamber n x y →
    qLe (x (n - 1)) (y (n - 1)) ∧
    (qEq (y (n - 1)) (x (n - 1)) → ∀ i, i < n → qEq (y i) (x i))

/-- Common-denominator reduction of `IsRuler`. -/
theorem isRuler_of_common_den {n M : Nat} {hM : 0 < M} {x : Nat → Q} {z : Nat → Int}
    (hn : 0 < n)
    (hx : ∀ i, i < n → qEq (x i) ⟨z i, M, hM⟩)
    (h0 : z 0 = 0)
    (h1 : ∀ i j, i < j → j < n → (M : Int) ≤ z j - z i)
    (h2 : ∀ i j u v, i < j → j < n → u < v → v < n → (i ≠ u ∨ j ≠ v) →
      (M : Int) ≤ iabs ((z j - z i) - (z v - z u))) :
    IsRuler n x := by
  refine ⟨?_, ?_, ?_⟩
  · exact qEq_trans (hx 0 hn) (by rw [h0]; exact qEq_symm (qZero_same_den hM))
  · intro i j hij hj
    have hi : i < n := by omega
    have hs : qEq (qSub (x j) (x i)) ⟨z j - z i, M, hM⟩ :=
      qEq_trans (qEq_sub (hx j hj) (hx i hi)) qSub_same_den
    exact qEq_congr_qLe (qEq_symm (qOne_same_den hM)) (qEq_symm hs) (qLe_same_den.mpr (h1 i j hij hj))
  · intro i j u v hij hj huv hv hne
    have hi : i < n := by omega
    have hu : u < n := by omega
    have hs1 : qEq (qSub (x j) (x i)) ⟨z j - z i, M, hM⟩ :=
      qEq_trans (qEq_sub (hx j hj) (hx i hi)) qSub_same_den
    have hs2 : qEq (qSub (x v) (x u)) ⟨z v - z u, M, hM⟩ :=
      qEq_trans (qEq_sub (hx v hv) (hx u hu)) qSub_same_den
    have hs : qEq (qAbs (qSub (qSub (x j) (x i)) (qSub (x v) (x u))))
                  ⟨iabs ((z j - z i) - (z v - z u)), M, hM⟩ :=
      qEq_abs (qEq_trans (qEq_sub hs1 hs2) qSub_same_den)
    exact qEq_congr_qLe (qEq_symm (qOne_same_den hM)) (qEq_symm hs)
      (qLe_same_den.mpr (h2 i j u v hij hj huv hv hne))

/-- Extract common-denominator integer inequalities from `IsRuler`. -/
theorem isRuler_to_int {n M : Nat} {hM : 0 < M} {x : Nat → Q} {z : Nat → Int}
    (hn : 0 < n)
    (hr : IsRuler n x)
    (hx : ∀ i, i < n → qEq (x i) ⟨z i, M, hM⟩) :
    z 0 = 0 ∧
    (∀ i j, i < j → j < n → (M : Int) ≤ z j - z i) ∧
    (∀ i j u v, i < j → j < n → u < v → v < n → (i ≠ u ∨ j ≠ v) →
      (M : Int) ≤ iabs ((z j - z i) - (z v - z u))) := by
  refine ⟨?_, ?_, ?_⟩
  · have h0 : qEq ⟨z 0, M, hM⟩ ⟨0, M, hM⟩ :=
      qEq_trans (qEq_symm (hx 0 hn)) (qEq_trans hr.1 (qZero_same_den hM))
    exact qEq_same_den.mp h0
  · intro i j hij hj
    have hi : i < n := by omega
    have hs : qEq (qSub (x j) (x i)) ⟨z j - z i, M, hM⟩ :=
      qEq_trans (qEq_sub (hx j hj) (hx i hi)) qSub_same_den
    exact qLe_same_den.mp (qEq_congr_qLe (qOne_same_den hM) hs (hr.2.1 i j hij hj))
  · intro i j u v hij hj huv hv hne
    have hi : i < n := by omega
    have hu : u < n := by omega
    have hs1 : qEq (qSub (x j) (x i)) ⟨z j - z i, M, hM⟩ :=
      qEq_trans (qEq_sub (hx j hj) (hx i hi)) qSub_same_den
    have hs2 : qEq (qSub (x v) (x u)) ⟨z v - z u, M, hM⟩ :=
      qEq_trans (qEq_sub (hx v hv) (hx u hu)) qSub_same_den
    have hs : qEq (qAbs (qSub (qSub (x j) (x i)) (qSub (x v) (x u))))
                  ⟨iabs ((z j - z i) - (z v - z u)), M, hM⟩ :=
      qEq_abs (qEq_trans (qEq_sub hs1 hs2) qSub_same_den)
    exact qLe_same_den.mp (qEq_congr_qLe (qOne_same_den hM) hs (hr.2.2 i j u v hij hj huv hv hne))

/-- Extract common-denominator order constraint from `InChamber`. -/
theorem inChamber_to_int {n Mx My : Nat} {hMx : 0 < Mx} {hMy : 0 < My}
    {x y : Nat → Q} {zx zy : Nat → Int}
    (hc : InChamber n x y)
    (hx : ∀ i, i < n → qEq (x i) ⟨zx i, Mx, hMx⟩)
    (hy : ∀ i, i < n → qEq (y i) ⟨zy i, My, hMy⟩)
    {i j u v : Nat} (hij : i < j) (hj : j < n) (huv : u < v) (hv : v < n)
    (hlt : zx j - zx i < zx v - zx u) :
    (My : Int) ≤ (zy v - zy u) - (zy j - zy i) := by
  have hi : i < n := by omega
  have hu : u < n := by omega
  have hx1 : qEq (qSub (x j) (x i)) ⟨zx j - zx i, Mx, hMx⟩ :=
    qEq_trans (qEq_sub (hx j hj) (hx i hi)) qSub_same_den
  have hx2 : qEq (qSub (x v) (x u)) ⟨zx v - zx u, Mx, hMx⟩ :=
    qEq_trans (qEq_sub (hx v hv) (hx u hu)) qSub_same_den
  have hqlt : qLt (qSub (x j) (x i)) (qSub (x v) (x u)) :=
    qEq_congr_qLt (qEq_symm hx1) (qEq_symm hx2) (qLt_same_den.mpr hlt)
  have hqle := hc.2 i j u v hij hj huv hv hqlt
  have hy1 : qEq (qSub (y j) (y i)) ⟨zy j - zy i, My, hMy⟩ :=
    qEq_trans (qEq_sub (hy j hj) (hy i hi)) qSub_same_den
  have hy2 : qEq (qSub (y v) (y u)) ⟨zy v - zy u, My, hMy⟩ :=
    qEq_trans (qEq_sub (hy v hv) (hy u hu)) qSub_same_den
  have hys : qEq (qSub (qSub (y v) (y u)) (qSub (y j) (y i)))
                 ⟨(zy v - zy u) - (zy j - zy i), My, hMy⟩ :=
    qEq_trans (qEq_sub hy2 hy1) qSub_same_den
  exact qLe_same_den.mp (qEq_congr_qLe (qOne_same_den hMy) hys hqle)

/-! ### Section 3: Theorem 1 — Universal Chamber-Doubling Lifting -/

/-- Chamber-doubling map: append a mark at `2 * x(n-1) + 1`. -/
def doubleRuler (n : Nat) (x : Nat → Q) (i : Nat) : Q :=
  if i < n then x i else qAdd (qMul (qOfInt 2) (x (n - 1))) qOne

/-- Iterated chamber-doubling (`k` steps). -/
def iterDouble (n : Nat) (x : Nat → Q) : Nat → Nat → Q
  | 0 => x
  | k + 1 => doubleRuler (n + k) (iterDouble n x k)

/-- Theorem 1 (Part 1): Chamber-doubling preserves Notik Definition 1 for all `n >= 2`. -/
theorem thm1_doubling_isRuler {n : Nat} {x : Nat → Q} (hn : 2 ≤ n) (hr : IsRuler n x) :
    IsRuler (n + 1) (doubleRuler n x) := by
  obtain ⟨M, hM, z, hz⟩ := exists_common_den n x
  have ⟨hz0, hz1, hz2⟩ := isRuler_to_int (by omega) hr hz
  let zd : Nat → Int := fun i => if i < n then z i else 2 * z (n - 1) + (M : Int)
  have hzd : ∀ i, i < n + 1 → qEq (doubleRuler n x i) ⟨zd i, M, hM⟩ := by
    intro i hi
    unfold doubleRuler
    dsimp only [zd]
    by_cases hlt : i < n
    · simp only [hlt, ↓reduceIte]; exact hz i hlt
    · simp only [hlt, ↓reduceIte]
      have hlast : qEq (x (n - 1)) ⟨z (n - 1), M, hM⟩ := hz (n - 1) (by omega)
      have h2 : qEq (qMul (qOfInt 2) (x (n - 1))) ⟨2 * z (n - 1), M, hM⟩ := by
        have hm := qEq_mul (qEq_refl (qOfInt 2)) hlast
        refine qEq_trans hm ?_
        unfold qEq qMul qOfInt; simp
      exact qEq_trans (qEq_add h2 (qOne_same_den hM)) qAdd_same_den
  have hmono : ∀ a b, a < b → b < n → z a < z b := by
    intro a b hab hb; have := hz1 a b hab hb; omega
  have hnonneg : ∀ a, a < n → 0 ≤ z a := by
    intro a ha
    by_cases h0 : a = 0
    · subst h0; omega
    · have := hz1 0 a (by omega) ha; omega
  have hle_last : ∀ a, a < n → z a ≤ z (n - 1) := by
    intro a ha
    by_cases hlast : a = n - 1
    · subst hlast; omega
    · have := hz1 a (n - 1) (by omega) (by omega); omega
  refine isRuler_of_common_den (by omega) hzd ?_ ?_ ?_
  · dsimp only [zd]; split; exact hz0; omega
  · intro i j hij hj
    dsimp only [zd]
    by_cases hjn : j < n
    · have hin : i < n := by omega
      simp only [hin, hjn, ↓reduceIte]
      exact hz1 i j hij hjn
    · have hj_eq : j = n := by omega
      have hin : i < n := by omega
      simp only [hin, hjn, ↓reduceIte]
      have hle := hle_last i hin
      have hnn := hnonneg (n - 1) (by omega)
      omega
  · intro i j u v hij hj huv hv hne
    dsimp only [zd]
    by_cases hjn : j < n <;> by_cases hvn : v < n
    · have hin : i < n := by omega
      have hun : u < n := by omega
      simp only [hin, hjn, hun, hvn, ↓reduceIte]
      exact hz2 i j u v hij hjn huv hvn hne
    · have hin : i < n := by omega
      have hun : u < n := by omega
      simp only [hin, hjn, hun, hvn, ↓reduceIte]
      have hle_j := hle_last j hjn
      have hnn_i := hnonneg i hin
      have hle_u := hle_last u hun
      unfold iabs
      have hdiff : (z j - z i) - (2 * z (n - 1) + ↑M - z u) ≤ -(M : Int) := by omega
      split <;> omega
    · have hin : i < n := by omega
      have hun : u < n := by omega
      simp only [hin, hjn, hun, hvn, ↓reduceIte]
      have hle_v := hle_last v hvn
      have hnn_u := hnonneg u hun
      have hle_i := hle_last i hin
      unfold iabs
      have hdiff : (2 * z (n - 1) + ↑M - z i) - (z v - z u) ≥ (M : Int) := by omega
      split <;> omega
    · have hj_eq : j = n := by omega
      have hv_eq : v = n := by omega
      have hin : i < n := by omega
      have hun : u < n := by omega
      have hiu : i ≠ u := by omega
      simp only [hin, hjn, hun, hvn, ↓reduceIte]
      have hsub : (2 * z (n - 1) + ↑M - z i) - (2 * z (n - 1) + ↑M - z u) = z u - z i := by omega
      rw [hsub]
      by_cases hlt : i < u
      · have := hz1 i u hlt hun
        unfold iabs; split <;> omega
      · have hgt : u < i := by omega
        have := hz1 u i hgt hin
        unfold iabs; split <;> omega

/-- Theorem 1 (Part 2): Chamber-doubling preserves unique chamber optimality for all `n >= 2`. -/
theorem thm1_doubling_uniqueOpt {n : Nat} {x : Nat → Q} (hn : 2 ≤ n) (hu : UniqueChamberOpt n x) :
    UniqueChamberOpt (n + 1) (doubleRuler n x) := by
  refine ⟨thm1_doubling_isRuler hn hu.1, ?_⟩
  intro y hy
  -- Restrict `y` to the first `n` marks: it lies in `C(x)`.
  have hy_sub : InChamber n x y := by
    refine ⟨⟨hy.1.1, ?_, ?_⟩, ?_⟩
    · intro i j hij hj; exact hy.1.2.1 i j hij (by omega)
    · intro i j u v hij hj huv hv hne; exact hy.1.2.2 i j u v hij (by omega) huv (by omega) hne
    · intro i j u v hij hj huv hv hlt
      have hx_ij : qEq (doubleRuler n x j) (x j) := by unfold doubleRuler; split; exact qEq_refl _; omega
      have hx_i : qEq (doubleRuler n x i) (x i) := by unfold doubleRuler; split; exact qEq_refl _; omega
      have hx_v : qEq (doubleRuler n x v) (x v) := by unfold doubleRuler; split; exact qEq_refl _; omega
      have hx_u : qEq (doubleRuler n x u) (x u) := by unfold doubleRuler; split; exact qEq_refl _; omega
      have hlt' : qLt (qSub (doubleRuler n x j) (doubleRuler n x i))
                      (qSub (doubleRuler n x v) (doubleRuler n x u)) :=
        qEq_congr_qLt (qEq_symm (qEq_sub hx_ij hx_i)) (qEq_symm (qEq_sub hx_v hx_u)) hlt
      exact hy.2 i j u v hij (by omega) huv (by omega) hlt'
  have ⟨hopt_le, hopt_eq⟩ := hu.2 y hy_sub
  -- Extract the bridge inequality `2 * y(n-1) + 1 <= y(n)` from `InChamber (n+1)`.
  obtain ⟨Mx, hMx, zx, hzx⟩ := exists_common_den n x
  obtain ⟨My, hMy, zy, hzy⟩ := exists_common_den (n + 1) y
  have ⟨hzx0, _, _⟩ := isRuler_to_int (by omega) hu.1 hzx
  have ⟨hzy0, _, _⟩ := isRuler_to_int (by omega) hy.1 hzy
  -- In `doubleRuler n x`: `(0, n-1)` has diff `L_n`, while `(n-1, n)` has diff `L_n + 1 > L_n`.
  have hzd : ∀ i, i < n + 1 → qEq (doubleRuler n x i) ⟨if i < n then zx i else 2 * zx (n - 1) + (Mx : Int), Mx, hMx⟩ := by
    intro i hi
    unfold doubleRuler
    by_cases hlt : i < n
    · simp only [hlt, ↓reduceIte]; exact hzx i hlt
    · simp only [hlt, ↓reduceIte]
      have hlast := hzx (n - 1) (by omega)
      have h2 : qEq (qMul (qOfInt 2) (x (n - 1))) ⟨2 * zx (n - 1), Mx, hMx⟩ := by
        refine qEq_trans (qEq_mul (qEq_refl (qOfInt 2)) hlast) ?_
        unfold qEq qMul qOfInt; simp
      exact qEq_trans (qEq_add h2 (qOne_same_den hMx)) qAdd_same_den
  have hbridge_int : (My : Int) ≤ (zy n - zy (n - 1)) - (zy (n - 1) - zy 0) := by
    have hlt_br : (if n - 1 < n then zx (n - 1) else 2 * zx (n - 1) + (Mx : Int)) -
                  (if 0 < n then zx 0 else 2 * zx (n - 1) + (Mx : Int)) <
                  (if n < n then zx n else 2 * zx (n - 1) + (Mx : Int)) -
                  (if n - 1 < n then zx (n - 1) else 2 * zx (n - 1) + (Mx : Int)) := by
      have h1 : n - 1 < n := by omega
      have h2 : 0 < n := by omega
      have h3 : ¬ (n < n) := by omega
      simp only [h1, h2, h3, ↓reduceIte]
      omega
    exact inChamber_to_int hy hzd hzy (by omega) (by omega) (by omega) (by omega) hlt_br
  -- Also `x (n-1) <= y (n-1)` in cross-multiplied form: `zx (n-1) * My <= zy (n-1) * Mx`.
  have hle_cross : zx (n - 1) * (My : Int) ≤ zy (n - 1) * (Mx : Int) := by
    have := qEq_congr_qLe (hzx (n - 1) (by omega)) (hzy (n - 1) (by omega)) hopt_le
    exact this
  have hlast_d : qEq (doubleRuler n x n) ⟨2 * zx (n - 1) + (Mx : Int), Mx, hMx⟩ := by
    simpa using hzd n (by omega)
  have hyn : qEq (y n) ⟨zy n, My, hMy⟩ := hzy n (by omega)
  have hle_final : qLe (doubleRuler n x (n + 1 - 1)) (y (n + 1 - 1)) := by
    have hsimp : n + 1 - 1 = n := by omega
    rw [hsimp]
    refine qEq_congr_qLe (qEq_symm hlast_d) (qEq_symm hyn) ?_
    unfold qLe; simp only
    have hbr2 : (2 * zy (n - 1) + (My : Int)) * (Mx : Int) ≤ zy n * (Mx : Int) :=
      Int.mul_le_mul_of_nonneg_right (by omega) (by omega)
    have e1 : (2 * zy (n - 1) + (My : Int)) * (Mx : Int) = 2 * (zy (n - 1) * (Mx : Int)) + (My : Int) * (Mx : Int) := by
      rw [Int.add_mul, Int.mul_assoc]
    have e2 : (2 * zx (n - 1) + (Mx : Int)) * (My : Int) = 2 * (zx (n - 1) * (My : Int)) + (Mx : Int) * (My : Int) := by
      rw [Int.add_mul, Int.mul_assoc]
    have e3 : (My : Int) * (Mx : Int) = (Mx : Int) * (My : Int) := Int.mul_comm _ _
    omega
  refine ⟨hle_final, ?_⟩
  intro heq_n
  have hsimp : n + 1 - 1 = n := by omega
  rw [hsimp] at heq_n
  have heq_cross : zy n * (Mx : Int) = (2 * zx (n - 1) + (Mx : Int)) * (My : Int) := by
    have := qEq_trans (qEq_symm hyn) (qEq_trans heq_n hlast_d)
    exact this
  have hbr2 : (2 * zy (n - 1) + (My : Int)) * (Mx : Int) ≤ zy n * (Mx : Int) :=
    Int.mul_le_mul_of_nonneg_right (by omega) (by omega)
  have hge_cross : zy (n - 1) * (Mx : Int) ≤ zx (n - 1) * (My : Int) := by
    have h2 : 2 * (zy (n - 1) * (Mx : Int)) ≤ 2 * (zx (n - 1) * (My : Int)) := by
      have e1 : (2 * zy (n - 1) + (My : Int)) * (Mx : Int) = 2 * (zy (n - 1) * (Mx : Int)) + (My : Int) * (Mx : Int) := by
        rw [Int.add_mul, Int.mul_assoc]
      have e2 : (2 * zx (n - 1) + (Mx : Int)) * (My : Int) = 2 * (zx (n - 1) * (My : Int)) + (Mx : Int) * (My : Int) := by
        rw [Int.add_mul, Int.mul_assoc]
      have e3 : (My : Int) * (Mx : Int) = (Mx : Int) * (My : Int) := Int.mul_comm _ _
      omega
    omega
  have heq_prev : qEq (y (n - 1)) (x (n - 1)) := by
    refine qEq_trans (hzy (n - 1) (by omega)) (qEq_trans ?_ (qEq_symm (hzx (n - 1) (by omega))))
    unfold qEq; simp only; omega
  have hall_prev := hopt_eq heq_prev
  intro i hi
  by_cases hlt : i < n
  · unfold doubleRuler; simp only [hlt, ↓reduceIte]; exact hall_prev i hlt
  · have hi_eq : i = n := by omega
    subst hi_eq; exact heq_n

/-- Iterated chamber-doubling preserves unique chamber optimality for any `k >= 0`. -/
theorem thm1_iter_uniqueOpt {n : Nat} {x : Nat → Q} (hn : 2 ≤ n) (hu : UniqueChamberOpt n x) :
    ∀ k, UniqueChamberOpt (n + k) (iterDouble n x k)
  | 0 => hu
  | k + 1 => by
      have ih := thm1_iter_uniqueOpt hn hu k
      have hstep := thm1_doubling_uniqueOpt (by omega : 2 ≤ n + k) ih
      simpa [iterDouble, Nat.add_assoc] using hstep

/-- Iterated chamber-doubling preserves all initial marks `i < n`. -/
theorem iterDouble_prefix {n : Nat} {x : Nat → Q} :
    ∀ k i, i < n → iterDouble n x k i = x i
  | 0, _, _ => rfl
  | k + 1, i, hi => by
      unfold iterDouble doubleRuler
      have hlt : i < n + k := by omega
      simp only [hlt, ↓reduceIte]
      exact iterDouble_prefix k i hi

/-- Exact length recurrence of iterated chamber-doubling: `L_{k+1} = 2 * L_k + 1`. -/
theorem iterDouble_len_step {n : Nat} {x : Nat → Q} (hn : 2 ≤ n) (k : Nat) :
    iterDouble n x (k + 1) (n + (k + 1) - 1) =
    qAdd (qMul (qOfInt 2) (iterDouble n x k (n + k - 1))) qOne := by
  have h1 : n + (k + 1) - 1 = n + k := by omega
  have h2 : ¬ (n + k < n + k) := by omega
  rw [h1]
  simp only [iterDouble, doubleRuler, h2, ↓reduceIte]

/-- Closed-form length after `k` doublings: `(L + 1) * 2^k - 1`. -/
theorem iterDouble_len_formula {n : Nat} {x : Nat → Q} (hn : 2 ≤ n)
    {p : Int} {d : Nat} {hd : 0 < d} (hL : qEq (x (n - 1)) ⟨p, d, hd⟩) :
    ∀ k, qEq (iterDouble n x k (n + k - 1)) ⟨(p + (d : Int)) * ((2 ^ k : Nat) : Int) - (d : Int), d, hd⟩
  | 0 => by
      simp only [iterDouble, Nat.add_zero, Nat.pow_zero]
      have h1 : (p + (d : Int)) * ((1 : Nat) : Int) - (d : Int) = p := by omega
      rw [h1]; exact hL
  | k + 1 => by
      rw [iterDouble_len_step hn k]
      have ih := iterDouble_len_formula hn hL k
      have h2 : qEq (qMul (qOfInt 2) (iterDouble n x k (n + k - 1)))
                    ⟨2 * ((p + (d : Int)) * ((2 ^ k : Nat) : Int) - (d : Int)), d, hd⟩ := by
        refine qEq_trans (qEq_mul (qEq_refl (qOfInt 2)) ih) ?_
        unfold qEq qMul qOfInt; simp
      refine qEq_trans (qEq_add h2 (qOne_same_den hd)) (qEq_trans qAdd_same_den ?_)
      rw [qEq_same_den]
      have hpow : ((2 ^ (k + 1) : Nat) : Int) = 2 * ((2 ^ k : Nat) : Int) := by
        rw [Nat.pow_succ, Nat.mul_comm, Int.natCast_mul]; simp
      rw [hpow]
      have hmul : (p + (d : Int)) * (2 * ((2 ^ k : Nat) : Int)) = 2 * ((p + (d : Int)) * ((2 ^ k : Nat) : Int)) := by
        rw [Int.mul_left_comm]
      omega

/-! ### Section 4: Kernel-Verified Linear Combination Engine (`FixedCert` and `BlockCert`) -/

/-- Sum of `f 0 + f 1 + ... + f (m-1)`. -/
def sumFin (f : Nat → Int) : Nat → Int
  | 0 => 0
  | m + 1 => sumFin f m + f m

theorem sumFin_congr {f g : Nat → Int} : ∀ m, (∀ i, i < m → f i = g i) → sumFin f m = sumFin g m
  | 0, _ => rfl
  | m + 1, h => by
      simp only [sumFin]
      rw [sumFin_congr m (fun i hi => h i (by omega)), h m (by omega)]

theorem sumFin_zero : ∀ m, sumFin (fun _ => 0) m = 0
  | 0 => rfl
  | m + 1 => by simp [sumFin, sumFin_zero m]

theorem sumFin_add (f g : Nat → Int) : ∀ m, sumFin (fun i => f i + g i) m = sumFin f m + sumFin g m
  | 0 => by simp [sumFin]
  | m + 1 => by simp only [sumFin, sumFin_add f g m]; omega

theorem sumFin_mul_left (c : Int) (f : Nat → Int) : ∀ m, sumFin (fun i => c * f i) m = c * sumFin f m
  | 0 => by simp [sumFin]
  | m + 1 => by simp only [sumFin, sumFin_mul_left c f m, Int.mul_add]

theorem sumFin_swap (f : Nat → Nat → Int) :
    ∀ a b, sumFin (fun i => sumFin (fun j => f i j) b) a = sumFin (fun j => sumFin (fun i => f i j) a) b
  | 0, b => by simp [sumFin, sumFin_zero]
  | a + 1, b => by
      simp only [sumFin]
      rw [sumFin_swap f a b, ← sumFin_add]

theorem sumFin_single {n t : Nat} (ht : t < n) (c : Int) :
    sumFin (fun v => if v = t then c else 0) n = c := by
  induction n with
  | zero => omega
  | succ k ih =>
      simp only [sumFin]
      by_cases h : k = t
      · subst h
        have h0 : sumFin (fun v => if v = k then c else 0) k = 0 := by
          rw [sumFin_congr (g := fun _ => 0) k (fun i hi => by split; omega; rfl), sumFin_zero]
        simp [h0]
      · have hne : ¬ (k = t) := h
        simp only [hne, ↓reduceIte, Int.add_zero]
        exact ih (by omega)

theorem sumFin_le {f g : Nat → Int} : ∀ m, (∀ i, i < m → f i ≤ g i) → sumFin f m ≤ sumFin g m
  | 0, _ => by simp [sumFin]
  | m + 1, h => by
      simp only [sumFin]
      have h1 := sumFin_le m (fun i hi => h i (by omega))
      have h2 := h m (by omega)
      omega

theorem sumFin_eq_of_le {f g : Nat → Int} :
    ∀ m, (∀ i, i < m → f i ≤ g i) → sumFin f m = sumFin g m → ∀ i, i < m → f i = g i
  | 0, _, _, _, hi => by omega
  | m + 1, hle, heq, i, hi => by
      simp only [sumFin] at heq
      have hsum := sumFin_le m (fun j hj => hle j (by omega))
      have hlast := hle m (by omega)
      have hsum_eq : sumFin f m = sumFin g m := by omega
      have hlast_eq : f m = g m := by omega
      by_cases him : i = m
      · subst him; exact hlast_eq
      · exact sumFin_eq_of_le m (fun j hj => hle j (by omega)) hsum_eq i (by omega)

/-- Evaluate adjacent chamber row `r` on integer mark vector `z`. -/
def rowVal (order : List (Nat × Nat)) (z : Nat → Int) : Nat → Int
  | 0 =>
      let p := order.getD 0 (0, 0)
      z p.2 - z p.1
  | r + 1 =>
      let p2 := order.getD (r + 1) (0, 0)
      let p1 := order.getD r (0, 0)
      (z p2.2 - z p2.1) - (z p1.2 - z p1.1)

/-- Coefficient of variable `z v` in `rowVal order z r`. -/
def rowCoeff (order : List (Nat × Nat)) (r v : Nat) : Int :=
  match r with
  | 0 =>
      let p := order.getD 0 (0, 0)
      (if v = p.2 then 1 else 0) - (if v = p.1 then 1 else 0)
  | r' + 1 =>
      let p2 := order.getD (r' + 1) (0, 0)
      let p1 := order.getD r' (0, 0)
      ((if v = p2.2 then 1 else 0) - (if v = p2.1 then 1 else 0)) -
      ((if v = p1.2 then 1 else 0) - (if v = p1.1 then 1 else 0))

theorem diff_eq_sumFin {n : Nat} (z : Nat → Int) {i j : Nat} (hi : i < n) (hj : j < n) :
    z j - z i = sumFin (fun v => ((if v = j then 1 else 0) - (if v = i then 1 else 0)) * z v) n := by
  have h1 : sumFin (fun v => (if v = j then 1 else 0) * z v) n = z j := by
    rw [sumFin_congr (g := fun v => if v = j then z j else 0) n (fun v _ => by
      by_cases h : v = j
      · subst h; simp
      · simp [h]), sumFin_single hj]
  have h2 : sumFin (fun v => (if v = i then 1 else 0) * z v) n = z i := by
    rw [sumFin_congr (g := fun v => if v = i then z i else 0) n (fun v _ => by
      by_cases h : v = i
      · subst h; simp
      · simp [h]), sumFin_single hi]
  have h3 : sumFin (fun v => ((if v = j then 1 else 0) - (if v = i then 1 else 0)) * z v) n =
            sumFin (fun v => (if v = j then 1 else 0) * z v) n +
            sumFin (fun v => -((if v = i then 1 else 0) * z v)) n := by
    rw [← sumFin_add]
    exact sumFin_congr n (fun v _ => by rw [Int.sub_mul]; omega)
  have h4 : sumFin (fun v => -((if v = i then 1 else 0) * z v)) n = -z i := by
    have hmul := sumFin_mul_left (-1) (fun v => (if v = i then 1 else 0) * z v) n
    rw [h2] at hmul
    have hEq : sumFin (fun v => -((if v = i then 1 else 0) * z v)) n =
               sumFin (fun v => (-1) * ((if v = i then 1 else 0) * z v)) n :=
      sumFin_congr n (fun v _ => by omega)
    rw [hEq, hmul]; omega
  omega

/-- Every adjacent chamber row `r` equals its exact linear combination over `z 0 .. z (n-1)`. -/
theorem rowVal_eq_sumFin {n : Nat} (order : List (Nat × Nat)) (z : Nat → Int)
    (hord : ∀ p ∈ order, p.1 < n ∧ p.2 < n)
    (hn : 0 < n) (r : Nat) :
    rowVal order z r = sumFin (fun v => rowCoeff order r v * z v) n := by
  have hget : ∀ idx, (order.getD idx (0, 0)).1 < n ∧ (order.getD idx (0, 0)).2 < n := by
    intro idx
    unfold List.getD
    cases h : order[idx]? with
    | none => simp [hn]
    | some p =>
        simp only [Option.getD_some]
        exact hord p (List.mem_of_getElem? h)
  cases r with
  | zero =>
      simp only [rowVal, rowCoeff]
      have ⟨h1, h2⟩ := hget 0
      exact diff_eq_sumFin z h1 h2
  | succ r' =>
      simp only [rowVal, rowCoeff]
      have ⟨h1, h2⟩ := hget (r' + 1)
      have ⟨h3, h4⟩ := hget r'
      rw [diff_eq_sumFin z h1 h2, diff_eq_sumFin z h3 h4]
      let f2 : Nat → Int := fun v => ((if v = (order.getD (r' + 1) (0, 0)).2 then 1 else 0) -
                                      (if v = (order.getD (r' + 1) (0, 0)).1 then 1 else 0)) * z v
      let f1 : Nat → Int := fun v => ((if v = (order.getD r' (0, 0)).2 then 1 else 0) -
                                      (if v = (order.getD r' (0, 0)).1 then 1 else 0)) * z v
      have hneg : -sumFin f1 n = sumFin (fun v => -f1 v) n := by
        have hm := sumFin_mul_left (-1) f1 n
        have hc : sumFin (fun v => -f1 v) n = sumFin (fun v => (-1) * f1 v) n :=
          sumFin_congr n (fun v _ => by omega)
        rw [hc, hm]; omega
      have hadd := sumFin_add f2 (fun v => -f1 v) n
      have hcongr : sumFin (fun v => f2 v + -f1 v) n =
                    sumFin (fun v => (((if v = (order.getD (r' + 1) (0, 0)).2 then 1 else 0) -
                                       (if v = (order.getD (r' + 1) (0, 0)).1 then 1 else 0)) -
                                      ((if v = (order.getD r' (0, 0)).2 then 1 else 0) -
                                       (if v = (order.getD r' (0, 0)).1 then 1 else 0))) * z v) n := by
        exact sumFin_congr n (fun v _ => by simp only [f1, f2, Int.sub_mul]; omega)
      change sumFin f2 n - sumFin f1 n = _
      omega

/-- Column coefficient of variable `v` in a linear combination `sum_j coeffs[j] * row(basisIdx[j])`. -/
def colSum (order : List (Nat × Nat)) (basisIdx : List Nat) (coeffs : List Int) (v : Nat) : Int :=
  sumFin (fun j => coeffs.getD j 0 * rowCoeff order (basisIdx.getD j 0) v) basisIdx.length

/-- Master linear-combination identity: any row combination equals the variable sum weighted by `colSum`. -/
theorem lincomb_eq_colSum {n : Nat} (order : List (Nat × Nat)) (basisIdx : List Nat)
    (coeffs : List Int) (z : Nat → Int)
    (hord : ∀ p ∈ order, p.1 < n ∧ p.2 < n)
    (hn : 0 < n) (hz0 : z 0 = 0) :
    sumFin (fun j => coeffs.getD j 0 * rowVal order z (basisIdx.getD j 0)) basisIdx.length =
    sumFin (fun v => if v = 0 then 0 else colSum order basisIdx coeffs v * z v) n := by
  have h1 : sumFin (fun j => coeffs.getD j 0 * rowVal order z (basisIdx.getD j 0)) basisIdx.length =
            sumFin (fun j => sumFin (fun v => coeffs.getD j 0 * (rowCoeff order (basisIdx.getD j 0) v * z v)) n) basisIdx.length := by
    refine sumFin_congr _ (fun j _ => ?_)
    rw [rowVal_eq_sumFin order z hord hn, ← sumFin_mul_left]
  rw [h1, sumFin_swap]
  refine sumFin_congr n (fun v _ => ?_)
  by_cases hv : v = 0
  · subst hv
    simp only [↓reduceIte, hz0, Int.mul_zero]
    rw [sumFin_zero]
  · simp only [hv, ↓reduceIte]
    unfold colSum
    have hmul : sumFin (fun j => coeffs.getD j 0 * (rowCoeff order (basisIdx.getD j 0) v * z v)) basisIdx.length =
                sumFin (fun j => (coeffs.getD j 0 * rowCoeff order (basisIdx.getD j 0) v) * z v) basisIdx.length :=
      sumFin_congr _ (fun j _ => by rw [Int.mul_assoc])
    rw [hmul]
    -- Factor out `z v` on the right
    have hright : ∀ m (f : Nat → Int), sumFin (fun j => f j * z v) m = sumFin f m * z v := by
      intro m f
      induction m with
      | zero => simp [sumFin]
      | succ k ih => simp only [sumFin, ih, Int.add_mul]
    exact hright _ _

/-- If `colSum` matches `D` at `target > 0` and `0` at all other `v` in `1..n-1`, the combination equals `D * z target`. -/
theorem lincomb_eq_single {n : Nat} (order : List (Nat × Nat)) (basisIdx : List Nat)
    (coeffs : List Int) (z : Nat → Int) (D : Int) (target : Nat)
    (hord : ∀ p ∈ order, p.1 < n ∧ p.2 < n)
    (hn : 0 < n) (hz0 : z 0 = 0) (ht : target < n) (ht0 : 0 < target)
    (hcol : ∀ v, 1 ≤ v → v < n → colSum order basisIdx coeffs v = if v = target then D else 0) :
    sumFin (fun j => coeffs.getD j 0 * rowVal order z (basisIdx.getD j 0)) basisIdx.length = D * z target := by
  rw [lincomb_eq_colSum order basisIdx coeffs z hord hn hz0]
  have hcongr : sumFin (fun v => if v = 0 then 0 else colSum order basisIdx coeffs v * z v) n =
                sumFin (fun v => if v = target then D * z target else 0) n := by
    refine sumFin_congr n (fun v hv => ?_)
    by_cases hv0 : v = 0
    · subst hv0
      have hne : ¬ (0 = target) := by omega
      simp [hne]
    · simp only [hv0, ↓reduceIte]
      rw [hcol v (by omega) hv]
      by_cases hvt : v = target
      · subst hvt; simp
      · simp [hvt]
  rw [hcongr, sumFin_single ht]

/-- Helper boolean quantifiers over `0..m-1`. -/
def allFin (m : Nat) (p : Nat → Bool) : Bool :=
  match m with
  | 0 => true
  | k + 1 => allFin k p && p k

theorem allFin_iff {m : Nat} {p : Nat → Bool} :
    allFin m p = true ↔ ∀ i, i < m → p i = true := by
  induction m with
  | zero => simp [allFin]
  | succ k ih =>
      simp only [allFin, Bool.and_eq_true, ih]
      constructor
      · intro ⟨h1, h2⟩ i hi
        by_cases hik : i = k
        · subst hik; exact h2
        · exact h1 i (by omega)
      · intro h
        exact ⟨fun i hi => h i (by omega), h k (by omega)⟩

/-- Check that every pair `(i, j)` with `i < j < n` appears at some index in `order`. -/
def findPairIdx (order : List (Nat × Nat)) (target : Nat × Nat) : Option Nat :=
  let rec go : List (Nat × Nat) → Nat → Option Nat
    | [], _ => none
    | p :: ps, idx => if p == target then some idx else go ps (idx + 1)
  go order 0

theorem findPairIdx_go_sound :
    ∀ (l : List (Nat × Nat)) (base : Nat) (target : Nat × Nat) (idx : Nat),
      findPairIdx.go target l base = some idx →
      base ≤ idx ∧ idx < base + l.length ∧ l.getD (idx - base) (0, 0) = target
  | [], _, _, _, h => by simp [findPairIdx.go] at h
  | p :: ps, base, target, idx, h => by
      unfold findPairIdx.go at h
      by_cases hp : (p == target) = true
      · simp only [hp, ↓reduceIte, Option.some.injEq] at h
        subst h
        have hpeq : p = target := by simpa using hp
        simp [List.getD, hpeq]
      · simp only [hp, Bool.false_eq_true, ↓reduceIte] at h
        have ⟨h1, h2, h3⟩ := findPairIdx_go_sound ps (base + 1) target idx h
        refine ⟨by omega, by simp; omega, ?_⟩
        have hsub : idx - base = (idx - (base + 1)) + 1 := by omega
        rw [hsub]
        simpa [List.getD] using h3

theorem findPairIdx_sound {order : List (Nat × Nat)} {target : Nat × Nat} {idx : Nat}
    (h : findPairIdx order target = some idx) :
    idx < order.length ∧ order.getD idx (0, 0) = target := by
  have ⟨_, h2, h3⟩ := findPairIdx_go_sound order 0 target idx h
  exact ⟨by simpa using h2, by simpa using h3⟩

/-- Telescoping lower bound along a strictly ordered list `order`. -/
theorem telescope_order {order : List (Nat × Nat)} {z : Nat → Int} {D : Int}
    (hD : 0 ≤ D)
    (hstep : ∀ r, r + 1 < order.length →
      D ≤ (z (order.getD (r + 1) (0, 0)).2 - z (order.getD (r + 1) (0, 0)).1) -
          (z (order.getD r (0, 0)).2 - z (order.getD r (0, 0)).1)) :
    ∀ r1 r2, r1 < r2 → r2 < order.length →
      D ≤ (z (order.getD r2 (0, 0)).2 - z (order.getD r2 (0, 0)).1) -
          (z (order.getD r1 (0, 0)).2 - z (order.getD r1 (0, 0)).1) := by
  intro r1 r2 hlt hr2
  induction r2 with
  | zero => omega
  | succ k ih =>
      have hs := hstep k hr2
      by_cases heq : r1 = k
      · subst heq; exact hs
      · have hp := ih (by omega) (by omega)
        omega

/-- Self-contained certificate for a fixed unique chamber optimum (`OGR_4`, `OGR_5`, `P_7`, `P_8^(3)`, `P_8^(2)`). -/
structure FixedCert where
  n : Nat
  D : Nat
  marks : List Int
  order : List (Nat × Nat)
  basisIdx : List Nat
  u : List Int
  markCoeffs : List (List Int)

def FixedCert.marksQ (c : FixedCert) (hD : 0 < c.D) (i : Nat) : Q :=
  ⟨c.marks.getD i 0, c.D, hD⟩

def FixedCert.check (c : FixedCert) : Bool :=
  decide (2 ≤ c.n) &&
  decide (0 < c.D) &&
  decide (c.marks.length = c.n) &&
  decide (c.marks.getD 0 0 = 0) &&
  decide (0 < c.order.length) &&
  decide (c.basisIdx.length = c.n - 1) &&
  decide (c.u.length = c.n - 1) &&
  decide (c.markCoeffs.length = c.n - 1) &&
  -- 1. Every order entry `(i, j)` has `i < j < n`
  allFin c.order.length (fun r =>
    let p := c.order.getD r (0, 0)
    decide (p.1 < p.2 ∧ p.2 < c.n)) &&
  -- 2. Every pair `(i, j)` with `i < j < n` appears in `order`
  allFin c.n (fun i =>
    allFin c.n (fun j =>
      if i < j then (findPairIdx c.order (i, j)).isSome else true)) &&
  -- 3. `d_(1) >= D` and adjacent differences increase by `>= D`
  decide ((c.D : Int) ≤ c.marks.getD (c.order.getD 0 (0, 0)).2 0 - c.marks.getD (c.order.getD 0 (0, 0)).1 0) &&
  allFin (c.order.length - 1) (fun r =>
    let p1 := c.order.getD r (0, 0)
    let p2 := c.order.getD (r + 1) (0, 0)
    decide ((c.D : Int) ≤ (c.marks.getD p2.2 0 - c.marks.getD p2.1 0) -
                          (c.marks.getD p1.2 0 - c.marks.getD p1.1 0))) &&
  -- 4. Basis indices in range, `u > 0`, dual column sums match `D * e_{n-1}`, and `sum u = marks[n-1]`
  allFin c.basisIdx.length (fun j =>
    decide (c.basisIdx.getD j 0 < c.order.length) && decide (0 < c.u.getD j 0)) &&
  allFin (c.n - 1) (fun t =>
    let v := t + 1
    decide (colSum c.order c.basisIdx c.u v = if v = c.n - 1 then (c.D : Int) else 0)) &&
  decide (sumFin (fun j => c.u.getD j 0) c.basisIdx.length = c.marks.getD (c.n - 1) 0) &&
  -- 5. Inverse mark reconstruction for every `m = 1..n-1`
  allFin (c.n - 1) (fun t =>
    let m := t + 1
    let rowC := c.markCoeffs.getD t []
    decide (rowC.length = c.basisIdx.length) &&
    allFin (c.n - 1) (fun s =>
      let v := s + 1
      decide (colSum c.order c.basisIdx rowC v = if v = m then (c.D : Int) else 0)) &&
    decide (sumFin (fun j => rowC.getD j 0) c.basisIdx.length = c.marks.getD m 0))

/-- Soundness of `FixedCert.check`: a passing certificate proves `UniqueChamberOpt` directly in Lean. -/
theorem FixedCert.sound (c : FixedCert) (h : c.check = true) :
    ∃ hD : 0 < c.D, UniqueChamberOpt c.n (c.marksQ hD) := by
  unfold FixedCert.check at h
  simp only [Bool.and_eq_true, decide_eq_true_eq, allFin_iff] at h
  rcases h with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hn, hD⟩, hmlen⟩, hm0⟩, hord_pos⟩, hblen⟩, hulen⟩, hmclen⟩,
    hord_bnd⟩, hord_cov⟩, hd1⟩, hadj⟩, hbasis_u⟩, hdual_col⟩, hdual_sum⟩, hinv⟩
  refine ⟨hD, ?_⟩
  let z : Nat → Int := fun i => c.marks.getD i 0
  have hord_mem : ∀ p ∈ c.order, p.1 < c.n ∧ p.2 < c.n := by
    intro p hp
    have ⟨r, hr, hget⟩ := List.mem_iff_getElem.mp hp
    have hb := hord_bnd r hr
    have hpeq : c.order.getD r (0, 0) = p := by
      unfold List.getD; rw [List.getElem?_eq_getElem hr]; simp [hget]
    rw [hpeq] at hb; omega
  have htele := telescope_order (order := c.order) (z := z) (D := (c.D : Int)) (by omega) (fun r hr => hadj r (by omega))
  -- Prove `IsRuler c.n (c.marksQ hD)`
  have hruler : IsRuler c.n (c.marksQ hD) := by
    refine isRuler_of_common_den (by omega) (fun i _ => qEq_refl _) hm0 ?_ ?_
    · intro i j hij hj
      have hcov := hord_cov i (by omega) j hj
      simp only [hij, ↓reduceIte, Option.isSome_iff_exists] at hcov
      obtain ⟨r, hr⟩ := hcov
      have ⟨hr_lt, hr_eq⟩ := findPairIdx_sound hr
      by_cases hr0 : r = 0
      · subst hr0; rw [hr_eq] at hd1; exact hd1
      · have hgt := htele 0 r (by omega) hr_lt
        rw [hr_eq] at hgt; dsimp only [z] at hgt; omega
    · intro i j u v hij hj huv hv hne
      have hc1 := hord_cov i (by omega) j hj
      simp only [hij, ↓reduceIte, Option.isSome_iff_exists] at hc1
      obtain ⟨r1, hr1⟩ := hc1
      have ⟨hr1_lt, hr1_eq⟩ := findPairIdx_sound hr1
      have hc2 := hord_cov u (by omega) v hv
      simp only [huv, ↓reduceIte, Option.isSome_iff_exists] at hc2
      obtain ⟨r2, hr2⟩ := hc2
      have ⟨hr2_lt, hr2_eq⟩ := findPairIdx_sound hr2
      have hrne : r1 ≠ r2 := by
        intro heq; subst heq; rw [hr1_eq] at hr2_eq
        cases hr2_eq; exact hne.elim (fun h => h rfl) (fun h => h rfl)
      by_cases hlt : r1 < r2
      · have ht := htele r1 r2 hlt hr2_lt
        rw [hr1_eq, hr2_eq] at ht; dsimp only [z] at ht
        unfold iabs; split <;> omega
      · have ht := htele r2 r1 (by omega) hr1_lt
        rw [hr1_eq, hr2_eq] at ht; dsimp only [z] at ht
        unfold iabs; split <;> omega
  refine ⟨hruler, ?_⟩
  intro y hy
  obtain ⟨My, hMy, zy, hzy⟩ := exists_common_den c.n y
  have ⟨hzy0, hzy1, _⟩ := isRuler_to_int (by omega) hy.1 hzy
  -- Every row `r < c.order.length` satisfies `My <= rowVal c.order zy r`.
  have hrow_ge : ∀ r, r < c.order.length → (My : Int) ≤ rowVal c.order zy r := by
    intro r hr
    cases r with
    | zero =>
        unfold rowVal
        have hb := hord_bnd 0 hr
        exact hzy1 _ _ hb.1 hb.2
    | succ r' =>
        unfold rowVal
        have hb1 := hord_bnd r' (by omega)
        have hb2 := hord_bnd (r' + 1) hr
        have hstep := hadj r' (by omega)
        have hlt_z : z (c.order.getD r' (0, 0)).2 - z (c.order.getD r' (0, 0)).1 <
                     z (c.order.getD (r' + 1) (0, 0)).2 - z (c.order.getD (r' + 1) (0, 0)).1 := by
          dsimp only [z]; omega
        exact inChamber_to_int hy (fun i _ => qEq_refl _) hzy hb1.1 hb1.2 hb2.1 hb2.2 hlt_z
  -- Dual linear combination identity on `zy`: `D * zy (n-1) = sum_j u[j] * rowVal(basisIdx[j])`.
  have hdual_id : sumFin (fun j => c.u.getD j 0 * rowVal c.order zy (c.basisIdx.getD j 0)) c.basisIdx.length =
                  (c.D : Int) * zy (c.n - 1) := by
    refine lincomb_eq_single c.order c.basisIdx c.u zy (c.D : Int) (c.n - 1) hord_mem (by omega) hzy0 (by omega) (by omega) ?_
    intro v hv1 hvn
    have := hdual_col (v - 1) (by omega)
    have hv_eq : v - 1 + 1 = v := by omega
    rw [hv_eq] at this; exact this
  have hterm_le : ∀ j, j < c.basisIdx.length →
      c.u.getD j 0 * (My : Int) ≤ c.u.getD j 0 * rowVal c.order zy (c.basisIdx.getD j 0) := by
    intro j hj
    have ⟨hidx, hu_pos⟩ := hbasis_u j hj
    exact Int.mul_le_mul_of_nonneg_left (hrow_ge _ hidx) (by omega)
  have hsum_le : sumFin (fun j => c.u.getD j 0 * (My : Int)) c.basisIdx.length ≤
                 (c.D : Int) * zy (c.n - 1) := by
    rw [← hdual_id]; exact sumFin_le _ hterm_le
  have hsum_lhs : sumFin (fun j => c.u.getD j 0 * (My : Int)) c.basisIdx.length =
                  z (c.n - 1) * (My : Int) := by
    have hright : ∀ m (f : Nat → Int), sumFin (fun j => f j * (My : Int)) m = sumFin f m * (My : Int) := by
      intro m f; induction m with | zero => simp [sumFin] | succ k ih => simp only [sumFin, ih, Int.add_mul]
    rw [hright, hdual_sum]
  have hle_opt : qLe (c.marksQ hD (c.n - 1)) (y (c.n - 1)) := by
    refine qEq_congr_qLe (qEq_refl _) (qEq_symm (hzy (c.n - 1) (by omega))) ?_
    unfold qLe FixedCert.marksQ; simp only
    dsimp only [z] at hsum_lhs
    have e : zy (c.n - 1) * (c.D : Int) = (c.D : Int) * zy (c.n - 1) := Int.mul_comm _ _
    omega
  refine ⟨hle_opt, ?_⟩
  intro heq_last
  have heq_int : (c.D : Int) * zy (c.n - 1) = z (c.n - 1) * (My : Int) := by
    have h1 := qEq_trans (qEq_symm (hzy (c.n - 1) (by omega))) heq_last
    unfold qEq FixedCert.marksQ at h1; simp only at h1
    dsimp only [z]
    have e : zy (c.n - 1) * (c.D : Int) = (c.D : Int) * zy (c.n - 1) := Int.mul_comm _ _
    omega
  -- Equality forces every basis row `j` to be tight (`rowVal = My`).
  have htight : ∀ j, j < c.basisIdx.length → rowVal c.order zy (c.basisIdx.getD j 0) = (My : Int) := by
    intro j hj
    have heq_term := sumFin_eq_of_le c.basisIdx.length hterm_le (by rw [hsum_lhs, hdual_id, heq_int]) j hj
    have ⟨_, hu_pos⟩ := hbasis_u j hj
    exact (Int.eq_of_mul_eq_mul_left (by omega) heq_term).symm
  -- Reconstruct every mark `i < c.n` via `markCoeffs`.
  intro i hi
  by_cases hi0 : i = 0
  · subst hi0
    refine qEq_trans (hzy 0 hi) ?_
    unfold qEq FixedCert.marksQ; simp only
    rw [hzy0, hm0]; simp
  · have ⟨⟨_, hcol_m⟩, hsum_m⟩ := hinv (i - 1) (by omega)
    have hi_eq : i - 1 + 1 = i := by omega
    rw [hi_eq] at hcol_m hsum_m
    have hrec : sumFin (fun j => (c.markCoeffs.getD (i - 1) []).getD j 0 * rowVal c.order zy (c.basisIdx.getD j 0)) c.basisIdx.length =
                (c.D : Int) * zy i := by
      refine lincomb_eq_single c.order c.basisIdx (c.markCoeffs.getD (i - 1) []) zy (c.D : Int) i hord_mem (by omega) hzy0 hi (by omega) ?_
      intro v hv1 hvn
      have := hcol_m (v - 1) (by omega)
      have hv_eq : v - 1 + 1 = v := by omega
      rw [hv_eq] at this; exact this
    have hrec2 : sumFin (fun j => (c.markCoeffs.getD (i - 1) []).getD j 0 * rowVal c.order zy (c.basisIdx.getD j 0)) c.basisIdx.length =
                 z i * (My : Int) := by
      rw [sumFin_congr _ (fun j hj => by rw [htight j hj])]
      have hright : ∀ m (f : Nat → Int), sumFin (fun j => f j * (My : Int)) m = sumFin f m * (My : Int) := by
        intro m f; induction m with | zero => simp [sumFin] | succ k ih => simp only [sumFin, ih, Int.add_mul]
      rw [hright, hsum_m]
    refine qEq_trans (hzy i hi) ?_
    unfold qEq FixedCert.marksQ; simp only
    dsimp only [z] at hrec2
    have e : zy i * (c.D : Int) = (c.D : Int) * zy i := Int.mul_comm _ _
    omega

/-- Abstract parametric fractional-slope amplifier block specification (Definition 1 of the paper). -/
structure AmplifierSpec (nB : Nat) where
  nB_ge : 2 ≤ nB
  t0 : Nat
  t0_lt : t0 + 1 < nB
  sMin : Q
  y0 : Q
  c0 : Q
  y0_pos : qLt qZero y0
  block : Q → Nat → Q
  block_isRuler : ∀ S, qLe sMin S → IsRuler nB (block S)
  block_dmin : ∀ S, qLe sMin S → ∀ i j, i < j → j < nB → qLe (qAdd S qOne) (qSub (block S j) (block S i))
  block_len : ∀ S, qLe sMin S → qEq (block S (nB - 1)) (qAdd c0 (qMul y0 S))
  block_dual : ∀ S, qLe sMin S → ∀ y, InChamber nB (block S) y →
    qLe (qAdd c0 (qMul y0 (qSub (qSub (y (t0 + 1)) (y t0)) qOne))) (y (nB - 1)) ∧
    (qEq (y (nB - 1)) (qAdd c0 (qMul y0 S)) →
      qEq (qSub (y (t0 + 1)) (y t0)) (qAdd S qOne) →
      ∀ i, i < nB → qEq (y i) (block S i))

/-- Self-contained certificate for a parametric fractional-slope amplifier block. -/
structure BlockCert where
  n : Nat
  D : Nat
  t0 : Nat
  sNum : Nat
  sDen : Nat
  m0 : List Int
  ms : List Int
  order : List (Nat × Nat)
  basisIdx : List Nat
  u : List Int
  markCoeffs : List (List Int)

def BlockCert.blockQ (c : BlockCert) (hD : 0 < c.D) (S : Q) (i : Nat) : Q :=
  ⟨c.m0.getD i 0 * (S.den : Int) + c.ms.getD i 0 * S.num, c.D * S.den, Nat.mul_pos hD S.den_pos⟩

def BlockCert.check (c : BlockCert) : Bool :=
  decide (2 ≤ c.n) &&
  decide (0 < c.D) &&
  decide (c.t0 + 1 < c.n) &&
  decide (0 < c.sDen) &&
  decide (c.m0.length = c.n) &&
  decide (c.ms.length = c.n) &&
  decide (c.m0.getD 0 0 = 0) &&
  decide (c.ms.getD 0 0 = 0) &&
  decide (0 < c.order.length) &&
  decide (c.order.getD 0 (0, 0) = (c.t0, c.t0 + 1)) &&
  decide (c.basisIdx.length = c.n - 1) &&
  decide (c.basisIdx.getD 0 0 = 0) &&
  decide (c.u.length = c.n - 1) &&
  decide (c.markCoeffs.length = c.n - 1) &&
  -- 1. Single-gap minimum difference `d_(1)(block S) = 1 + S` identically
  decide (c.m0.getD (c.t0 + 1) 0 - c.m0.getD c.t0 0 = (c.D : Int)) &&
  decide (c.ms.getD (c.t0 + 1) 0 - c.ms.getD c.t0 0 = (c.D : Int)) &&
  -- 2. Every order entry `(i, j)` has `i < j < n` and covers all pairs
  allFin c.order.length (fun r =>
    let p := c.order.getD r (0, 0)
    decide (p.1 < p.2 ∧ p.2 < c.n)) &&
  allFin c.n (fun i =>
    allFin c.n (fun j =>
      if i < j then (findPairIdx c.order (i, j)).isSome else true)) &&
  -- 3. Adjacent slopes `b_r >= 0` and threshold `a_r * sDen + b_r * sNum >= D * sDen`
  allFin (c.order.length - 1) (fun r =>
    let p1 := c.order.getD r (0, 0)
    let p2 := c.order.getD (r + 1) (0, 0)
    let a := (c.m0.getD p2.2 0 - c.m0.getD p2.1 0) - (c.m0.getD p1.2 0 - c.m0.getD p1.1 0)
    let b := (c.ms.getD p2.2 0 - c.ms.getD p2.1 0) - (c.ms.getD p1.2 0 - c.ms.getD p1.1 0)
    decide (0 ≤ b ∧ (c.D : Int) * (c.sDen : Int) ≤ a * (c.sDen : Int) + b * (c.sNum : Int))) &&
  -- 4. Basis indices in range, `u > 0`, dual column sums match `D * e_{n-1}`, `sum u = m0[n-1]`, `u[0] = ms[n-1]`
  allFin c.basisIdx.length (fun j =>
    decide (c.basisIdx.getD j 0 < c.order.length) && decide (0 < c.u.getD j 0)) &&
  allFin (c.n - 1) (fun t =>
    let v := t + 1
    decide (colSum c.order c.basisIdx c.u v = if v = c.n - 1 then (c.D : Int) else 0)) &&
  decide (sumFin (fun j => c.u.getD j 0) c.basisIdx.length = c.m0.getD (c.n - 1) 0) &&
  decide (c.u.getD 0 0 = c.ms.getD (c.n - 1) 0) &&
  -- 5. Inverse mark reconstruction for every `m = 1..n-1`:
  --    `colSum = D * e_m`, `rowC[0] = ms[m]`, `sum(rowC) = m0[m]`
  allFin (c.n - 1) (fun t =>
    let m := t + 1
    let rowC := c.markCoeffs.getD t []
    decide (rowC.length = c.basisIdx.length) &&
    allFin (c.n - 1) (fun s =>
      let v := s + 1
      decide (colSum c.order c.basisIdx rowC v = if v = m then (c.D : Int) else 0)) &&
    decide (rowC.getD 0 0 = c.ms.getD m 0) &&
    decide (sumFin (fun j => rowC.getD j 0) c.basisIdx.length = c.m0.getD m 0))

/-- Helper: if `0 <= b`, `D * sDen <= a * sDen + b * sNum`, and `sNum / sDen <= S_n / S_d`, then `D * S_d <= a * S_d + b * S_n`. -/
theorem affine_ge_of_threshold {a b D : Int} {sNum sDen : Nat} {S : Q}
    (hsDen : 0 < sDen) (hb : 0 ≤ b)
    (hthr : D * (sDen : Int) ≤ a * (sDen : Int) + b * (sNum : Int))
    (hS : qLe ⟨(sNum : Int), sDen, hsDen⟩ S) :
    D * (S.den : Int) ≤ a * (S.den : Int) + b * S.num := by
  unfold qLe at hS; simp only at hS
  have hSd : (0 : Int) < (S.den : Int) := q_den_int_pos S
  have hsD : (0 : Int) < (sDen : Int) := by omega
  have h1 : D * (sDen : Int) * (S.den : Int) ≤ (a * (sDen : Int) + b * (sNum : Int)) * (S.den : Int) :=
    Int.mul_le_mul_of_nonneg_right hthr (by omega)
  have h2 : b * ((sNum : Int) * (S.den : Int)) ≤ b * (S.num * (sDen : Int)) :=
    Int.mul_le_mul_of_nonneg_left hS hb
  have h3 : (D * (S.den : Int)) * (sDen : Int) ≤ (a * (S.den : Int) + b * S.num) * (sDen : Int) := by
    have e1 : (D * (S.den : Int)) * (sDen : Int) = D * (sDen : Int) * (S.den : Int) := Int.mul_right_comm _ _ _
    have e2 : (a * (sDen : Int) + b * (sNum : Int)) * (S.den : Int) =
              a * (S.den : Int) * (sDen : Int) + b * ((sNum : Int) * (S.den : Int)) := by
      rw [Int.add_mul, Int.mul_right_comm a (sDen : Int) (S.den : Int), Int.mul_assoc b]
    have e3 : (a * (S.den : Int) + b * S.num) * (sDen : Int) =
              a * (S.den : Int) * (sDen : Int) + b * (S.num * (sDen : Int)) := by
      rw [Int.add_mul, Int.mul_assoc b]
    omega
  exact Int.le_of_mul_le_mul_right h3 hsD

/-- Soundness of `BlockCert.check`: any passing certificate yields a complete `AmplifierSpec c.n`. -/
theorem BlockCert.sound (c : BlockCert) (h : c.check = true) :
    ∃ (hD : 0 < c.D) (hsDen : 0 < c.sDen),
      ∃ (amp : AmplifierSpec c.n),
        amp.sMin = ⟨(c.sNum : Int), c.sDen, hsDen⟩ ∧
        amp.y0 = ⟨c.u.getD 0 0, c.D, hD⟩ ∧
        amp.c0 = ⟨c.m0.getD (c.n - 1) 0, c.D, hD⟩ ∧
        amp.block = c.blockQ hD := by
  unfold BlockCert.check at h
  simp only [Bool.and_eq_true, decide_eq_true_eq, allFin_iff] at h
  rcases h with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hn, hD⟩, ht0⟩, hsDen⟩, hm0len⟩, hmslen⟩, hm0_0⟩, hms_0⟩,
    hord_pos⟩, hord0⟩, hblen⟩, hb0⟩, hulen⟩, hmclen⟩, hm0_d1⟩, hms_d1⟩,
    hord_bnd⟩, hord_cov⟩, hadj⟩, hbasis_u⟩, hdual_col⟩, hdual_sum⟩, hu0_ms⟩, hinv⟩
  have hu0_pos : 0 < c.u.getD 0 0 := (hbasis_u 0 (by omega)).2
  have hord_mem : ∀ p ∈ c.order, p.1 < c.n ∧ p.2 < c.n := by
    intro p hp
    have ⟨r, hr, hget⟩ := List.mem_iff_getElem.mp hp
    have hb := hord_bnd r hr
    have hpeq : c.order.getD r (0, 0) = p := by
      unfold List.getD; rw [List.getElem?_eq_getElem hr]; simp [hget]
    rw [hpeq] at hb; omega
  let sMinQ : Q := ⟨(c.sNum : Int), c.sDen, hsDen⟩
  let y0Q : Q := ⟨c.u.getD 0 0, c.D, hD⟩
  let c0Q : Q := ⟨c.m0.getD (c.n - 1) 0, c.D, hD⟩
  -- For any `S >= sMin`, define integer marks `zS i = m0[i]*S.den + ms[i]*S.num` with common den `M = D * S.den`.
  have hstep_S : ∀ (S : Q), qLe sMinQ S → ∀ r, r + 1 < c.order.length →
      ((c.D * S.den : Nat) : Int) ≤
        ((c.m0.getD (c.order.getD (r + 1) (0, 0)).2 0 * (S.den : Int) +
          c.ms.getD (c.order.getD (r + 1) (0, 0)).2 0 * S.num) -
         (c.m0.getD (c.order.getD (r + 1) (0, 0)).1 0 * (S.den : Int) +
          c.ms.getD (c.order.getD (r + 1) (0, 0)).1 0 * S.num)) -
        ((c.m0.getD (c.order.getD r (0, 0)).2 0 * (S.den : Int) +
          c.ms.getD (c.order.getD r (0, 0)).2 0 * S.num) -
         (c.m0.getD (c.order.getD r (0, 0)).1 0 * (S.den : Int) +
          c.ms.getD (c.order.getD r (0, 0)).1 0 * S.num)) := by
    intro S hS r hr
    have ⟨hb_nn, hthr⟩ := hadj r (by omega)
    have hge := affine_ge_of_threshold hsDen hb_nn hthr hS
    simp only [Int.natCast_mul]
    simp only [Int.sub_mul] at hge
    omega
  have hd0_S : ∀ (S : Q),
      (c.m0.getD (c.t0 + 1) 0 * (S.den : Int) + c.ms.getD (c.t0 + 1) 0 * S.num) -
      (c.m0.getD c.t0 0 * (S.den : Int) + c.ms.getD c.t0 0 * S.num) =
      (c.D : Int) * (S.den : Int) + (c.D : Int) * S.num := by
    intro S
    have h1 : (c.m0.getD (c.t0 + 1) 0 - c.m0.getD c.t0 0) * (S.den : Int) = (c.D : Int) * (S.den : Int) := by
      rw [hm0_d1]
    have h2 : (c.ms.getD (c.t0 + 1) 0 - c.ms.getD c.t0 0) * S.num = (c.D : Int) * S.num := by
      rw [hms_d1]
    rw [Int.sub_mul] at h1 h2
    omega
  have hS_nonneg : ∀ (S : Q), qLe sMinQ S → 0 ≤ S.num := by
    intro S hS
    unfold qLe sMinQ at hS; simp only at hS
    have h1 : (0 : Int) ≤ (c.sNum : Int) * (S.den : Int) := Int.mul_nonneg (by omega) (by omega)
    have h2 : (0 : Int) ≤ S.num * (c.sDen : Int) := by omega
    have hsD : (0 : Int) < (c.sDen : Int) := by omega
    by_cases hneg : 0 ≤ S.num
    · exact hneg
    · exfalso
      have : S.num * (c.sDen : Int) < 0 := Int.mul_neg_of_neg_of_pos (by omega) hsD
      omega
  have h_isRuler : ∀ S, qLe sMinQ S → IsRuler c.n (c.blockQ hD S) := by
    intro S hS
    let M := c.D * S.den
    have hM : 0 < M := Nat.mul_pos hD S.den_pos
    let zS : Nat → Int := fun i => c.m0.getD i 0 * (S.den : Int) + c.ms.getD i 0 * S.num
    have htele := telescope_order (order := c.order) (z := zS) (D := (M : Int)) (by omega) (hstep_S S hS)
    have hSn := hS_nonneg S hS
    refine isRuler_of_common_den (by omega) (fun i _ => qEq_refl _) (by simp only [hm0_0, hms_0]; simp) ?_ ?_
    · intro i j hij hj
      have hcov := hord_cov i (by omega) j hj
      simp only [hij, ↓reduceIte, Option.isSome_iff_exists] at hcov
      obtain ⟨r, hr⟩ := hcov
      have ⟨hr_lt, hr_eq⟩ := findPairIdx_sound hr
      have hd0 : (M : Int) ≤ zS (c.order.getD 0 (0, 0)).2 - zS (c.order.getD 0 (0, 0)).1 := by
        rw [hord0]; dsimp only [zS, M]; rw [hd0_S S, Int.natCast_mul]
        have : 0 ≤ (c.D : Int) * S.num := Int.mul_nonneg (by omega) hSn
        omega
      by_cases hr0 : r = 0
      · subst hr0; rw [hr_eq] at hd0; exact hd0
      · have hgt := htele 0 r (by omega) hr_lt
        rw [hr_eq] at hgt; dsimp only [zS] at hgt hd0; omega
    · intro i j u v hij hj huv hv hne
      have hc1 := hord_cov i (by omega) j hj
      simp only [hij, ↓reduceIte, Option.isSome_iff_exists] at hc1
      obtain ⟨r1, hr1⟩ := hc1
      have ⟨hr1_lt, hr1_eq⟩ := findPairIdx_sound hr1
      have hc2 := hord_cov u (by omega) v hv
      simp only [huv, ↓reduceIte, Option.isSome_iff_exists] at hc2
      obtain ⟨r2, hr2⟩ := hc2
      have ⟨hr2_lt, hr2_eq⟩ := findPairIdx_sound hr2
      have hrne : r1 ≠ r2 := by
        intro heq; subst heq; rw [hr1_eq] at hr2_eq
        cases hr2_eq; exact hne.elim (fun h => h rfl) (fun h => h rfl)
      by_cases hlt : r1 < r2
      · have ht := htele r1 r2 hlt hr2_lt
        rw [hr1_eq, hr2_eq] at ht; dsimp only [zS] at ht
        unfold iabs; split <;> omega
      · have ht := htele r2 r1 (by omega) hr1_lt
        rw [hr1_eq, hr2_eq] at ht; dsimp only [zS] at ht
        unfold iabs; split <;> omega
  have h_dmin : ∀ S, qLe sMinQ S → ∀ i j, i < j → j < c.n →
      qLe (qAdd S qOne) (qSub (c.blockQ hD S j) (c.blockQ hD S i)) := by
    intro S hS i j hij hj
    let M := c.D * S.den
    have hM : 0 < M := Nat.mul_pos hD S.den_pos
    let zS : Nat → Int := fun i => c.m0.getD i 0 * (S.den : Int) + c.ms.getD i 0 * S.num
    have htele := telescope_order (order := c.order) (z := zS) (D := (M : Int)) (by omega) (hstep_S S hS)
    have hcov := hord_cov i (by omega) j hj
    simp only [hij, ↓reduceIte, Option.isSome_iff_exists] at hcov
    obtain ⟨r, hr⟩ := hcov
    have ⟨hr_lt, hr_eq⟩ := findPairIdx_sound hr
    have hd0 : (c.D : Int) * (S.den : Int) + (c.D : Int) * S.num ≤ zS j - zS i := by
      have h0eq : zS (c.order.getD 0 (0, 0)).2 - zS (c.order.getD 0 (0, 0)).1 =
                  (c.D : Int) * (S.den : Int) + (c.D : Int) * S.num := by
        rw [hord0]; exact hd0_S S
      by_cases hr0 : r = 0
      · subst hr0; rw [hr_eq] at h0eq; dsimp only at h0eq; omega
      · have hgt := htele 0 r (by omega) hr_lt
        rw [hr_eq] at hgt; dsimp only at hgt; omega
    have hS1 : qEq (qAdd S qOne) ⟨(c.D : Int) * (S.den : Int) + (c.D : Int) * S.num, M, hM⟩ := by
      unfold qEq qAdd qOne; simp only [M, Int.natCast_mul, Int.natCast_one, Int.mul_one, Int.one_mul, Int.add_mul]
      have e1 : S.num * ((c.D : Int) * (S.den : Int)) = (c.D : Int) * S.num * (S.den : Int) := by
        rw [Int.mul_left_comm, Int.mul_assoc]
      have e2 : (S.den : Int) * ((c.D : Int) * (S.den : Int)) = (c.D : Int) * (S.den : Int) * (S.den : Int) := by
        rw [Int.mul_left_comm, Int.mul_assoc]
      omega
    have hsub : qEq (qSub (c.blockQ hD S j) (c.blockQ hD S i)) ⟨zS j - zS i, M, hM⟩ := qSub_same_den
    exact qEq_congr_qLe (qEq_symm hS1) (qEq_symm hsub) (qLe_same_den.mpr hd0)
  have h_len : ∀ S, qLe sMinQ S → qEq (c.blockQ hD S (c.n - 1)) (qAdd c0Q (qMul y0Q S)) := by
    intro S _
    unfold qEq BlockCert.blockQ qAdd qMul c0Q y0Q
    simp only [Int.natCast_mul]
    rw [← hu0_ms]
    rw [Int.add_mul, Int.add_mul]
    have e1 : c.m0.getD (c.n - 1) 0 * (S.den : Int) * ((c.D : Int) * ((c.D : Int) * (S.den : Int))) =
              c.m0.getD (c.n - 1) 0 * ((c.D : Int) * (S.den : Int)) * ((c.D : Int) * (S.den : Int)) := by
      simp only [Int.mul_assoc]; rw [Int.mul_left_comm (S.den : Int) (c.D : Int)]
    have e2 : c.u.getD 0 0 * S.num * ((c.D : Int) * ((c.D : Int) * (S.den : Int))) =
              c.u.getD 0 0 * S.num * (c.D : Int) * ((c.D : Int) * (S.den : Int)) := by
      simp only [Int.mul_assoc]
    omega
  have h_dual : ∀ S, qLe sMinQ S → ∀ y, InChamber c.n (c.blockQ hD S) y →
      qLe (qAdd c0Q (qMul y0Q (qSub (qSub (y (c.t0 + 1)) (y c.t0)) qOne))) (y (c.n - 1)) ∧
      (qEq (y (c.n - 1)) (qAdd c0Q (qMul y0Q S)) →
        qEq (qSub (y (c.t0 + 1)) (y c.t0)) (qAdd S qOne) →
        ∀ i, i < c.n → qEq (y i) (c.blockQ hD S i)) := by
    intro S hS y hy
    obtain ⟨My, hMy, zy, hzy⟩ := exists_common_den c.n y
    have ⟨hzy0, _, _⟩ := isRuler_to_int (by omega) hy.1 hzy
    -- For every row `r` with `1 <= r < c.order.length`, `My <= rowVal c.order zy r`.
    have hrow_ge : ∀ r, 1 ≤ r → r < c.order.length → (My : Int) ≤ rowVal c.order zy r := by
      intro r hr1 hr
      cases r with
      | zero => omega
      | succ r' =>
          unfold rowVal
          have hb1 := hord_bnd r' (by omega)
          have hb2 := hord_bnd (r' + 1) hr
          have hst := hstep_S S hS r' hr
          have hMpos : (0 : Int) < ((c.D * S.den : Nat) : Int) := by
            have := Nat.mul_pos hD S.den_pos; omega
          have hlt_z : (c.m0.getD (c.order.getD r' (0, 0)).2 0 * (S.den : Int) +
                        c.ms.getD (c.order.getD r' (0, 0)).2 0 * S.num) -
                       (c.m0.getD (c.order.getD r' (0, 0)).1 0 * (S.den : Int) +
                        c.ms.getD (c.order.getD r' (0, 0)).1 0 * S.num) <
                       (c.m0.getD (c.order.getD (r' + 1) (0, 0)).2 0 * (S.den : Int) +
                        c.ms.getD (c.order.getD (r' + 1) (0, 0)).2 0 * S.num) -
                       (c.m0.getD (c.order.getD (r' + 1) (0, 0)).1 0 * (S.den : Int) +
                        c.ms.getD (c.order.getD (r' + 1) (0, 0)).1 0 * S.num) := by omega
          exact inChamber_to_int hy (fun i _ => qEq_refl _) hzy hb1.1 hb1.2 hb2.1 hb2.2 hlt_z
    -- Dual identity on `zy`: `D * zy (n-1) = sum_{j=0}^{k-1} u[j] * rowVal(basisIdx[j])`.
    have hdual_id : sumFin (fun j => c.u.getD j 0 * rowVal c.order zy (c.basisIdx.getD j 0)) c.basisIdx.length =
                    (c.D : Int) * zy (c.n - 1) := by
      refine lincomb_eq_single c.order c.basisIdx c.u zy (c.D : Int) (c.n - 1) hord_mem (by omega) hzy0 (by omega) (by omega) ?_
      intro v hv1 hvn
      have := hdual_col (v - 1) (by omega)
      have hv_eq : v - 1 + 1 = v := by omega
      rw [hv_eq] at this; exact this
    -- Compare each basis term `j`: for `j = 0`, `rowVal 0 = zy(t0+1) - zy(t0)`; for `j >= 1`, `rowVal >= My`.
    let g0y : Int := zy (c.t0 + 1) - zy c.t0
    have hrow0 : rowVal c.order zy (c.basisIdx.getD 0 0) = g0y := by
      rw [hb0]; unfold rowVal; rw [hord0]
    let targetTerm : Nat → Int := fun j =>
      if j = 0 then c.u.getD 0 0 * g0y else c.u.getD j 0 * (My : Int)
    have hterm_le : ∀ j, j < c.basisIdx.length →
        targetTerm j ≤ c.u.getD j 0 * rowVal c.order zy (c.basisIdx.getD j 0) := by
      intro j hj
      dsimp only [targetTerm]
      by_cases hj0 : j = 0
      · subst hj0; simp only [↓reduceIte, hrow0]; exact Int.le_refl _
      · simp only [hj0, ↓reduceIte]
        have ⟨hidx, hu_pos⟩ := hbasis_u j hj
        by_cases hbi0 : c.basisIdx.getD j 0 = 0
        · -- Even if `basisIdx[j] = 0`, `rowVal 0 >= My` since `y` is a ruler
          rw [hbi0]; unfold rowVal
          have hb := hord_bnd 0 hord_pos
          have hr1 := (isRuler_to_int (by omega) hy.1 hzy).2.1 _ _ hb.1 hb.2
          exact Int.mul_le_mul_of_nonneg_left hr1 (by omega)
        · exact Int.mul_le_mul_of_nonneg_left (hrow_ge _ (by omega) hidx) (by omega)
    have hsum_target : sumFin targetTerm c.basisIdx.length =
                       c.m0.getD (c.n - 1) 0 * (My : Int) + c.u.getD 0 0 * (g0y - (My : Int)) := by
      have hsplit : sumFin (fun j => c.u.getD j 0 * (My : Int)) c.basisIdx.length +
                    sumFin (fun j => if j = 0 then c.u.getD 0 0 * (g0y - (My : Int)) else 0) c.basisIdx.length =
                    sumFin targetTerm c.basisIdx.length := by
        rw [← sumFin_add]
        refine sumFin_congr _ (fun j _ => ?_)
        dsimp only [targetTerm]
        by_cases hj0 : j = 0
        · subst hj0; simp only [↓reduceIte, Int.mul_sub]; omega
        · simp [hj0]
      have hright : ∀ m (f : Nat → Int), sumFin (fun j => f j * (My : Int)) m = sumFin f m * (My : Int) := by
        intro m f; induction m with | zero => simp [sumFin] | succ k ih => simp only [sumFin, ih, Int.add_mul]
      rw [hright, hdual_sum, sumFin_single (by omega : 0 < c.basisIdx.length)] at hsplit
      omega
    have hsum_ineq : c.m0.getD (c.n - 1) 0 * (My : Int) + c.u.getD 0 0 * (g0y - (My : Int)) ≤
                     (c.D : Int) * zy (c.n - 1) := by
      rw [← hsum_target, ← hdual_id]; exact sumFin_le _ hterm_le
    -- Translate `hsum_ineq` to `qLe`.
    have h_qle : qLe (qAdd c0Q (qMul y0Q (qSub (qSub (y (c.t0 + 1)) (y c.t0)) qOne))) (y (c.n - 1)) := by
      have hg0 : qEq (qSub (y (c.t0 + 1)) (y c.t0)) ⟨g0y, My, hMy⟩ :=
        qEq_trans (qEq_sub (hzy (c.t0 + 1) ht0) (hzy c.t0 (by omega))) qSub_same_den
      have hg1 : qEq (qSub (qSub (y (c.t0 + 1)) (y c.t0)) qOne) ⟨g0y - (My : Int), My, hMy⟩ :=
        qEq_trans (qEq_sub hg0 (qOne_same_den hMy)) qSub_same_den
      have hprod : qEq (qMul y0Q (qSub (qSub (y (c.t0 + 1)) (y c.t0)) qOne))
                       ⟨c.u.getD 0 0 * (g0y - (My : Int)), c.D * My, Nat.mul_pos hD hMy⟩ :=
        qEq_mul (qEq_refl y0Q) hg1
      have hc0_s : qEq c0Q ⟨c.m0.getD (c.n - 1) 0 * (My : Int), c.D * My, Nat.mul_pos hD hMy⟩ := by
        unfold qEq c0Q; simp only [Int.natCast_mul]; rw [Int.mul_right_comm, Int.mul_assoc]
      have hlhs : qEq (qAdd c0Q (qMul y0Q (qSub (qSub (y (c.t0 + 1)) (y c.t0)) qOne)))
                      ⟨c.m0.getD (c.n - 1) 0 * (My : Int) + c.u.getD 0 0 * (g0y - (My : Int)), c.D * My, Nat.mul_pos hD hMy⟩ :=
        qEq_trans (qEq_add hc0_s hprod) qAdd_same_den
      have hrhs : qEq (y (c.n - 1)) ⟨(c.D : Int) * zy (c.n - 1), c.D * My, Nat.mul_pos hD hMy⟩ := by
        refine qEq_trans (hzy (c.n - 1) (by omega)) ?_
        unfold qEq; simp only [Int.natCast_mul]; rw [Int.mul_left_comm, Int.mul_assoc]
      exact qEq_congr_qLe (qEq_symm hlhs) (qEq_symm hrhs) (qLe_same_den.mpr hsum_ineq)
    refine ⟨h_qle, ?_⟩
    intro heq_len heq_d1
    -- From `heq_d1`: `(g0y - My) * S.den = S.num * My`, i.e., `g0y * S.den = (S.den + S.num) * My`.
    have hd1_int : g0y * (S.den : Int) = ((S.den : Int) + S.num) * (My : Int) := by
      have hg0 : qEq (qSub (y (c.t0 + 1)) (y c.t0)) ⟨g0y, My, hMy⟩ :=
        qEq_trans (qEq_sub (hzy (c.t0 + 1) ht0) (hzy c.t0 (by omega))) qSub_same_den
      have hq := qEq_trans (qEq_symm hg0) heq_d1
      unfold qEq qAdd qOne at hq
      simp only [Nat.mul_one, Int.natCast_one, Int.mul_one, Int.one_mul] at hq
      rw [Int.add_mul] at hq
      rw [Int.add_mul]; omega
    -- From `heq_len`: `D * zy(n-1) * S.den = (m0[n-1] * S.den + u[0] * S.num) * My`.
    have hlen_int : (c.D : Int) * zy (c.n - 1) * (S.den : Int) =
                    (c.m0.getD (c.n - 1) 0 * (S.den : Int) + c.u.getD 0 0 * S.num) * (My : Int) := by
      have h1 := qEq_trans (qEq_symm (hzy (c.n - 1) (by omega))) (qEq_trans heq_len (qEq_symm (h_len S hS)))
      unfold qEq BlockCert.blockQ at h1; simp only [Int.natCast_mul] at h1
      rw [← hu0_ms] at h1
      have e : zy (c.n - 1) * ((c.D : Int) * (S.den : Int)) = (c.D : Int) * zy (c.n - 1) * (S.den : Int) := by
        rw [Int.mul_left_comm, Int.mul_assoc]
      omega
    -- Therefore `sumFin targetTerm = D * zy(n-1)`!
    have hsum_eq : sumFin targetTerm c.basisIdx.length = (c.D : Int) * zy (c.n - 1) := by
      have hSd_pos : (S.den : Int) ≠ 0 := by have := S.den_pos; omega
      refine Int.eq_of_mul_eq_mul_right hSd_pos ?_
      rw [hsum_target, hlen_int, Int.add_mul, Int.mul_assoc (c.u.getD 0 0), Int.sub_mul, hd1_int]
      have hsimp : ((S.den : Int) + S.num) * (My : Int) - (My : Int) * (S.den : Int) = S.num * (My : Int) := by
        rw [Int.add_mul, Int.mul_comm (My : Int) (S.den : Int)]; omega
      rw [hsimp, Int.add_mul]
      have e1 : c.m0.getD (c.n - 1) 0 * (My : Int) * (S.den : Int) = c.m0.getD (c.n - 1) 0 * (S.den : Int) * (My : Int) :=
        Int.mul_right_comm _ _ _
      have e2 : c.u.getD 0 0 * (S.num * (My : Int)) = c.u.getD 0 0 * S.num * (My : Int) :=
        (Int.mul_assoc _ _ _).symm
      omega
    -- Every basis row `j >= 1` is tight (`rowVal = My`)!
    have htight : ∀ j, j < c.basisIdx.length →
        rowVal c.order zy (c.basisIdx.getD j 0) = if j = 0 then g0y else (My : Int) := by
      intro j hj
      by_cases hj0 : j = 0
      · subst hj0; simp only [↓reduceIte]; exact hrow0
      · simp only [hj0, ↓reduceIte]
        have heq_t := sumFin_eq_of_le c.basisIdx.length hterm_le (by rw [hsum_eq, ← hdual_id]) j hj
        dsimp only [targetTerm] at heq_t
        simp only [hj0, ↓reduceIte] at heq_t
        have ⟨_, hu_pos⟩ := hbasis_u j hj
        exact (Int.eq_of_mul_eq_mul_left (by omega) heq_t).symm
    -- Reconstruct every mark `i < c.n` via `markCoeffs`!
    intro i hi
    by_cases hi0 : i = 0
    · subst hi0
      refine qEq_trans (hzy 0 hi) ?_
      unfold qEq BlockCert.blockQ; simp only [hzy0, hm0_0, hms_0]; simp
    · have ⟨⟨⟨_, hcol_m⟩, hmc0⟩, hsum_m⟩ := hinv (i - 1) (by omega)
      have hi_eq : i - 1 + 1 = i := by omega
      rw [hi_eq] at hcol_m hmc0 hsum_m
      let rowC := c.markCoeffs.getD (i - 1) []
      have hrec : sumFin (fun j => rowC.getD j 0 * rowVal c.order zy (c.basisIdx.getD j 0)) c.basisIdx.length =
                  (c.D : Int) * zy i := by
        refine lincomb_eq_single c.order c.basisIdx rowC zy (c.D : Int) i hord_mem (by omega) hzy0 hi (by omega) ?_
        intro v hv1 hvn
        have := hcol_m (v - 1) (by omega)
        have hv_eq : v - 1 + 1 = v := by omega
        rw [hv_eq] at this; exact this
      have hrec_val : sumFin (fun j => rowC.getD j 0 * rowVal c.order zy (c.basisIdx.getD j 0)) c.basisIdx.length =
                      c.m0.getD i 0 * (My : Int) + c.ms.getD i 0 * (g0y - (My : Int)) := by
        rw [sumFin_congr _ (fun j hj => by rw [htight j hj])]
        have hsplit : sumFin (fun j => rowC.getD j 0 * (My : Int)) c.basisIdx.length +
                      sumFin (fun j => if j = 0 then rowC.getD 0 0 * (g0y - (My : Int)) else 0) c.basisIdx.length =
                      sumFin (fun j => rowC.getD j 0 * (if j = 0 then g0y else (My : Int))) c.basisIdx.length := by
          rw [← sumFin_add]
          refine sumFin_congr _ (fun j _ => ?_)
          by_cases hj0 : j = 0
          · subst hj0; simp only [↓reduceIte, Int.mul_sub]; omega
          · simp [hj0]
        have hright : ∀ m (f : Nat → Int), sumFin (fun j => f j * (My : Int)) m = sumFin f m * (My : Int) := by
          intro m f; induction m with | zero => simp [sumFin] | succ k ih => simp only [sumFin, ih, Int.add_mul]
        rw [hright, hsum_m, sumFin_single (by omega : 0 < c.basisIdx.length), hmc0] at hsplit
        omega
      refine qEq_trans (hzy i hi) ?_
      unfold qEq BlockCert.blockQ; simp only [Int.natCast_mul]
      have hmul_S : (c.D : Int) * zy i * (S.den : Int) =
                    (c.m0.getD i 0 * (S.den : Int) + c.ms.getD i 0 * S.num) * (My : Int) := by
        rw [← hrec, hrec_val, Int.add_mul, Int.mul_assoc (c.ms.getD i 0), Int.sub_mul, hd1_int]
        have hsimp : ((S.den : Int) + S.num) * (My : Int) - (My : Int) * (S.den : Int) = S.num * (My : Int) := by
          rw [Int.add_mul, Int.mul_comm (My : Int) (S.den : Int)]; omega
        rw [hsimp, Int.add_mul]
        have e1 : c.m0.getD i 0 * (My : Int) * (S.den : Int) = c.m0.getD i 0 * (S.den : Int) * (My : Int) :=
          Int.mul_right_comm _ _ _
        have e2 : c.ms.getD i 0 * (S.num * (My : Int)) = c.ms.getD i 0 * S.num * (My : Int) :=
          (Int.mul_assoc _ _ _).symm
        omega
      have e : zy i * ((c.D : Int) * (S.den : Int)) = (c.D : Int) * zy i * (S.den : Int) := by
        rw [Int.mul_left_comm, Int.mul_assoc]
      omega
  refine ⟨hD, hsDen, ⟨hn, c.t0, ht0, sMinQ, y0Q, c0Q, ?_, c.blockQ hD, h_isRuler, h_dmin, h_len, h_dual⟩, rfl, rfl, rfl, rfl⟩
  unfold qLt qZero y0Q; simp only [Int.zero_mul, Int.natCast_one, Int.mul_one]; exact hu0_pos

/-! ### Section 5: Lemma 2 — Cross-Bridge Separation & Block-Gluing Dual Uniqueness -/

/-- Glued `(nR + nB)`-mark ruler `R || B` with bridge gap `g_bridge = L(B) + 1`. -/
def glueRuler (nR : Nat) (R B : Nat → Q) (L_B : Q) (i : Nat) : Q :=
  if i < nR then R i else qAdd (qAdd (R (nR - 1)) (qAdd L_B qOne)) (B (i - nR))

/-- Lemma 2 (Part 1 — Cross-Bridge Separation): Gluing `R` and `B` with `d_min(B) >= L(R) + 1`
    and bridge gap `L(B) + 1` produces a valid real 1-separated Golomb ruler. -/
theorem lemma2_gluing_isRuler {nR nB : Nat} {R B : Nat → Q}
    (hnR : 2 ≤ nR) (hnB : 2 ≤ nB) (hR : IsRuler nR R) (hB : IsRuler nB B)
    (hsep : ∀ i j, i < j → j < nB → qLe (qAdd (R (nR - 1)) qOne) (qSub (B j) (B i))) :
    IsRuler (nR + nB) (glueRuler nR R B (B (nB - 1))) := by
  obtain ⟨MR, hMR, zR, hzR⟩ := exists_common_den nR R
  obtain ⟨MB, hMB, zB, hzB⟩ := exists_common_den nB B
  have ⟨hzR0, hzR1, hzR2⟩ := isRuler_to_int (by omega) hR hzR
  have ⟨hzB0, hzB1, hzB2⟩ := isRuler_to_int (by omega) hB hzB
  -- Lift both rulers to common denominator `M = MR * MB`.
  let M := MR * MB
  have hM : 0 < M := Nat.mul_pos hMR hMB
  let xR : Nat → Int := fun i => zR i * (MB : Int)
  let xB : Nat → Int := fun i => zB i * (MR : Int)
  have hxR : ∀ i, i < nR → qEq (R i) ⟨xR i, M, hM⟩ := by
    intro i hi; refine qEq_trans (hzR i hi) ?_
    unfold qEq; simp only [xR, M, Int.natCast_mul]; rw [Int.mul_right_comm, Int.mul_assoc]
  have hxB : ∀ i, i < nB → qEq (B i) ⟨xB i, M, hM⟩ := by
    intro i hi; refine qEq_trans (hzB i hi) ?_
    unfold qEq; simp only [xB, M, Int.natCast_mul]; rw [Int.mul_assoc]
  have hxR0 : xR 0 = 0 := by simp [xR, hzR0]
  have hxB0 : xB 0 = 0 := by simp [xB, hzB0]
  have hxR_nn : ∀ i, i < nR → 0 ≤ xR i := by
    intro i hi
    by_cases h0 : i = 0
    · subst h0; omega
    · have := hzR1 0 i (by omega) hi
      have : (0 : Int) ≤ zR i := by omega
      exact Int.mul_nonneg this (by omega)
  have hxR_le : ∀ i, i < nR → xR i ≤ xR (nR - 1) := by
    intro i hi
    by_cases hlast : i = nR - 1
    · subst hlast; omega
    · have := hzR1 i (nR - 1) (by omega) (by omega)
      have := Int.mul_le_mul_of_nonneg_right (by omega : zR i ≤ zR (nR - 1)) (by omega : (0 : Int) ≤ (MB : Int))
      dsimp only [xR]; omega
  have hxB_nn : ∀ i, i < nB → 0 ≤ xB i := by
    intro i hi
    by_cases h0 : i = 0
    · subst h0; omega
    · have := hzB1 0 i (by omega) hi
      have : (0 : Int) ≤ zB i := by omega
      exact Int.mul_nonneg this (by omega)
  have hxB_le : ∀ i, i < nB → xB i ≤ xB (nB - 1) := by
    intro i hi
    by_cases hlast : i = nB - 1
    · subst hlast; omega
    · have := hzB1 i (nB - 1) (by omega) (by omega)
      have := Int.mul_le_mul_of_nonneg_right (by omega : zB i ≤ zB (nB - 1)) (by omega : (0 : Int) ≤ (MR : Int))
      dsimp only [xB]; omega
  have hxB_sep : ∀ i j, i < j → j < nB → xR (nR - 1) + (M : Int) ≤ xB j - xB i := by
    intro i j hij hj
    have hs := hsep i j hij hj
    have h1 : qEq (qAdd (R (nR - 1)) qOne) ⟨xR (nR - 1) + (M : Int), M, hM⟩ :=
      qEq_trans (qEq_add (hxR (nR - 1) (by omega)) (qOne_same_den hM)) qAdd_same_den
    have h2 : qEq (qSub (B j) (B i)) ⟨xB j - xB i, M, hM⟩ :=
      qEq_trans (qEq_sub (hxB j hj) (hxB i (by omega))) qSub_same_den
    exact qLe_same_den.mp (qEq_congr_qLe h1 h2 hs)
  have hxR_diff : ∀ i j, i < j → j < nR → (M : Int) ≤ xR j - xR i := by
    intro i j hij hj
    have := Int.mul_le_mul_of_nonneg_right (hzR1 i j hij hj) (by omega : (0 : Int) ≤ (MB : Int))
    dsimp only [xR, M]; rw [Int.natCast_mul, Int.sub_mul] at *; omega
  have hxR_sep2 : ∀ i j u v, i < j → j < nR → u < v → v < nR → (i ≠ u ∨ j ≠ v) →
      (M : Int) ≤ iabs ((xR j - xR i) - (xR v - xR u)) := by
    intro i j u v hij hj huv hv hne
    have h2 := hzR2 i j u v hij hj huv hv hne
    have hm := Int.mul_le_mul_of_nonneg_right h2 (by omega : (0 : Int) ≤ (MB : Int))
    rw [← iabs_mul_nonneg (by omega : (0 : Int) ≤ (MB : Int))] at hm
    dsimp only [xR, M]; rw [Int.natCast_mul]
    have e : (zR j - zR i - (zR v - zR u)) * (MB : Int) = (zR j * ↑MB - zR i * ↑MB) - (zR v * ↑MB - zR u * ↑MB) := by
      simp only [Int.sub_mul]
    rw [e] at hm; exact hm
  have hxB_sep2 : ∀ i j u v, i < j → j < nB → u < v → v < nB → (i ≠ u ∨ j ≠ v) →
      (M : Int) ≤ iabs ((xB j - xB i) - (xB v - xB u)) := by
    intro i j u v hij hj huv hv hne
    have h2 := hzB2 i j u v hij hj huv hv hne
    have hm := Int.mul_le_mul_of_nonneg_right h2 (by omega : (0 : Int) ≤ (MR : Int))
    rw [← iabs_mul_nonneg (by omega : (0 : Int) ≤ (MR : Int))] at hm
    dsimp only [xB, M]; rw [Int.natCast_mul, Int.mul_comm (MR : Int) (MB : Int)]
    have e : (zB j - zB i - (zB v - zB u)) * (MR : Int) = (zB j * ↑MR - zB i * ↑MR) - (zB v * ↑MR - zB u * ↑MR) := by
      simp only [Int.sub_mul]
    rw [e] at hm; exact hm
  let zG : Nat → Int := fun i => if i < nR then xR i else xR (nR - 1) + xB (nB - 1) + (M : Int) + xB (i - nR)
  have hzG : ∀ i, i < nR + nB → qEq (glueRuler nR R B (B (nB - 1)) i) ⟨zG i, M, hM⟩ := by
    intro i hi
    unfold glueRuler; dsimp only [zG]
    by_cases hlt : i < nR
    · simp only [hlt, ↓reduceIte]; exact hxR i hlt
    · simp only [hlt, ↓reduceIte]
      have h1 : qEq (qAdd (B (nB - 1)) qOne) ⟨xB (nB - 1) + (M : Int), M, hM⟩ :=
        qEq_trans (qEq_add (hxB (nB - 1) (by omega)) (qOne_same_den hM)) qAdd_same_den
      have h2 : qEq (qAdd (R (nR - 1)) (qAdd (B (nB - 1)) qOne)) ⟨xR (nR - 1) + (xB (nB - 1) + (M : Int)), M, hM⟩ :=
        qEq_trans (qEq_add (hxR (nR - 1) (by omega)) h1) qAdd_same_den
      have h3 : qEq (qAdd (qAdd (R (nR - 1)) (qAdd (B (nB - 1)) qOne)) (B (i - nR)))
                    ⟨xR (nR - 1) + (xB (nB - 1) + (M : Int)) + xB (i - nR), M, hM⟩ :=
        qEq_trans (qEq_add h2 (hxB (i - nR) (by omega))) qAdd_same_den
      refine qEq_trans h3 ?_; rw [qEq_same_den]; omega
  refine isRuler_of_common_den (by omega) hzG (by dsimp only [zG]; split; exact hxR0; omega) ?_ ?_
  · intro i j hij hj
    dsimp only [zG]
    by_cases hi : i < nR <;> by_cases hjn : j < nR
    · simp only [hi, hjn, ↓reduceIte]; exact hxR_diff i j hij hjn
    · simp only [hi, hjn, ↓reduceIte]
      have := hxR_le i hi; have := hxB_nn (j - nR) (by omega); have := hxB_nn (nB - 1) (by omega); omega
    · omega
    · simp only [hi, hjn, ↓reduceIte]
      have hsep_ij := hxB_sep (i - nR) (j - nR) (by omega) (by omega)
      have := hxR_nn (nR - 1) (by omega); omega
  · -- Case split all pairs `(i, j)` and `(u, v)` across `{internal R, internal B, cross-bridge}`!
    intro i j u v hij hj huv hv hne
    dsimp only [zG]
    by_cases hi : i < nR <;> by_cases hjn : j < nR <;> by_cases hu : u < nR <;> by_cases hvn : v < nR
    · -- R vs R
      simp only [hi, hjn, hu, hvn, ↓reduceIte]; exact hxR_sep2 i j u v hij hjn huv hvn hne
    · -- R vs cross
      simp only [hi, hjn, hu, hvn, ↓reduceIte]
      have := hxR_le j hjn; have := hxR_nn i hi; have := hxR_le u hu
      have := hxB_nn (v - nR) (by omega); have := hxB_sep 0 (nB - 1) (by omega) (by omega)
      unfold iabs; split <;> omega
    · omega
    · -- R vs B
      simp only [hi, hjn, hu, hvn, ↓reduceIte]
      have := hxR_le j hjn; have := hxR_nn i hi
      have := hxB_sep (u - nR) (v - nR) (by omega) (by omega)
      unfold iabs; split <;> omega
    · -- cross vs R
      simp only [hi, hjn, hu, hvn, ↓reduceIte]
      have := hxR_le v hvn; have := hxR_nn u hu; have := hxR_le i hi
      have := hxB_nn (j - nR) (by omega); have := hxB_sep 0 (nB - 1) (by omega) (by omega)
      unfold iabs; split <;> omega
    · -- cross vs cross: `((xB(j') - xB(v')) - (xR(i) - xR(u)))`!
      simp only [hi, hjn, hu, hvn, ↓reduceIte]
      have hsimp : (xR (nR - 1) + xB (nB - 1) + ↑M + xB (j - nR) - xR i) -
                   (xR (nR - 1) + xB (nB - 1) + ↑M + xB (v - nR) - xR u) =
                   (xB (j - nR) - xB (v - nR)) - (xR i - xR u) := by omega
      rw [hsimp]
      by_cases hjv : j = v
      · have hiu : i ≠ u := by omega
        rw [hjv]
        by_cases hlt : i < u
        · have := hxR_diff i u hlt hu; unfold iabs; split <;> omega
        · have := hxR_diff u i (by omega) hi; unfold iabs; split <;> omega
      · by_cases hlt_jv : j < v
        · have hB_gap := hxB_sep (j - nR) (v - nR) (by omega) (by omega)
          have := hxR_nn i hi; have := hxR_le i hi; have := hxR_nn u hu; have := hxR_le u hu
          unfold iabs; split <;> omega
        · have hB_gap := hxB_sep (v - nR) (j - nR) (by omega) (by omega)
          have := hxR_nn i hi; have := hxR_le i hi; have := hxR_nn u hu; have := hxR_le u hu
          unfold iabs; split <;> omega
    · omega
    · -- cross vs B
      simp only [hi, hjn, hu, hvn, ↓reduceIte]
      have := hxR_le i hi; have := hxB_nn (j - nR) (by omega)
      have := hxB_le (v - nR) (by omega); have := hxB_nn (u - nR) (by omega)
      unfold iabs; split <;> omega
    · omega
    · omega
    · omega
    · omega
    · -- B vs R
      simp only [hi, hjn, hu, hvn, ↓reduceIte]
      have := hxR_le v hvn; have := hxR_nn u hu
      have := hxB_sep (i - nR) (j - nR) (by omega) (by omega)
      unfold iabs; split <;> omega
    · -- B vs cross
      simp only [hi, hjn, hu, hvn, ↓reduceIte]
      have := hxR_le u hu; have := hxB_nn (v - nR) (by omega)
      have := hxB_le (j - nR) (by omega); have := hxB_nn (i - nR) (by omega)
      unfold iabs; split <;> omega
    · omega
    · -- B vs B
      simp only [hi, hjn, hu, hvn, ↓reduceIte]
      have hsimp : (xR (nR - 1) + xB (nB - 1) + ↑M + xB (j - nR) - (xR (nR - 1) + xB (nB - 1) + ↑M + xB (i - nR))) -
                   (xR (nR - 1) + xB (nB - 1) + ↑M + xB (v - nR) - (xR (nR - 1) + xB (nB - 1) + ↑M + xB (u - nR))) =
                   (xB (j - nR) - xB (i - nR)) - (xB (v - nR) - xB (u - nR)) := by omega
      rw [hsimp]
      exact hxB_sep2 (i - nR) (j - nR) (u - nR) (v - nR) (by omega) (by omega) (by omega) (by omega) (by omega)

/-- Lemma 2 (Part 2 — Block-Gluing Dual Uniqueness): Gluing a unique chamber optimum `R`
    of length `L >= amp.sMin` with `amp.block L` produces a unique chamber optimum of exact
    length `(1 + 2 * y0) * L + (2 * c0 + 1)`. -/
theorem lemma2_gluing_uniqueOpt {nR nB : Nat} {R : Nat → Q} (amp : AmplifierSpec nB)
    (hnR : 2 ≤ nR) (hR : UniqueChamberOpt nR R) (hL_min : qLe amp.sMin (R (nR - 1))) :
    let L := R (nR - 1)
    let B := amp.block L
    let G := glueRuler nR R B (B (nB - 1))
    UniqueChamberOpt (nR + nB) G ∧
    qEq (G (nR + nB - 1)) (qAdd (qMul (qAdd qOne (qMul (qOfInt 2) amp.y0)) L)
                                (qAdd (qMul (qOfInt 2) amp.c0) qOne)) := by
  intro L B G
  have hB_ruler : IsRuler nB B := amp.block_isRuler L hL_min
  have hB_dmin : ∀ i j, i < j → j < nB → qLe (qAdd L qOne) (qSub (B j) (B i)) := amp.block_dmin L hL_min
  have hB_len : qEq (B (nB - 1)) (qAdd amp.c0 (qMul amp.y0 L)) := amp.block_len L hL_min
  have hG_ruler : IsRuler (nR + nB) G := lemma2_gluing_isRuler hnR amp.nB_ge hR.1 hB_ruler hB_dmin
  -- Exact length identity for `G (nR + nB - 1) = L + 2 * L(B) + 1`.
  have hG_len_eq : qEq (G (nR + nB - 1))
      (qAdd (qMul (qAdd qOne (qMul (qOfInt 2) amp.y0)) L) (qAdd (qMul (qOfInt 2) amp.c0) qOne)) := by
    have hidx : ¬ (nR + nB - 1 < nR) := by have := amp.nB_ge; omega
    have hsub : nR + nB - 1 - nR = nB - 1 := by have := amp.nB_ge; omega
    have hdef : G (nR + nB - 1) = qAdd (qAdd L (qAdd (B (nB - 1)) qOne)) (B (nB - 1)) := by
      dsimp only [G]; unfold glueRuler; simp only [hidx, ↓reduceIte, hsub]; rfl
    rw [hdef]
    refine qEq_trans (qEq_add (qEq_add (qEq_refl L) (qEq_add hB_len (qEq_refl qOne))) hB_len) ?_
    -- Clear denominators for `L`, `amp.y0`, `amp.c0` and verify polynomial identity.
    obtain ⟨M, hM, z, hz⟩ := exists_common_den 3 (fun i => match i with | 0 => L | 1 => amp.y0 | _ => amp.c0)
    have hL_q := hz 0 (by omega); simp only at hL_q
    have hy0_q := hz 1 (by omega); simp only at hy0_q
    have hc0_q := hz 2 (by omega); simp only at hc0_q
    -- Reduce both sides to `⟨..., M*M, _⟩`
    have hM2 : 0 < M * M := Nat.mul_pos hM hM
    have h1 : qEq (qAdd amp.c0 (qMul amp.y0 L)) ⟨z 2 * (M : Int) + z 1 * z 0, M * M, hM2⟩ := by
      have hc2 : qEq amp.c0 ⟨z 2 * (M : Int), M * M, hM2⟩ := by
        refine qEq_trans hc0_q ?_; unfold qEq; simp only [Int.natCast_mul]; rw [Int.mul_assoc]
      exact qEq_trans (qEq_add hc2 (qEq_mul hy0_q hL_q)) qAdd_same_den
    have hL2 : qEq L ⟨z 0 * (M : Int), M * M, hM2⟩ := by
      refine qEq_trans hL_q ?_; unfold qEq; simp only [Int.natCast_mul]; rw [Int.mul_assoc]
    have hlhs : qEq (qAdd (qAdd L (qAdd (qAdd amp.c0 (qMul amp.y0 L)) qOne)) (qAdd amp.c0 (qMul amp.y0 L)))
                    ⟨z 0 * (M : Int) + (z 2 * (M : Int) + z 1 * z 0 + ((M * M : Nat) : Int)) +
                     (z 2 * (M : Int) + z 1 * z 0), M * M, hM2⟩ := by
      have ha1 := qEq_trans (qEq_add h1 (qOne_same_den hM2)) qAdd_same_den
      have ha2 := qEq_trans (qEq_add hL2 ha1) qAdd_same_den
      exact qEq_trans (qEq_add ha2 h1) qAdd_same_den
    have h2y : qEq (qAdd qOne (qMul (qOfInt 2) amp.y0)) ⟨(M : Int) + 2 * z 1, M, hM⟩ := by
      have hm : qEq (qMul (qOfInt 2) amp.y0) ⟨2 * z 1, M, hM⟩ := by
        refine qEq_trans (qEq_mul (qEq_refl _) hy0_q) ?_; unfold qEq qMul qOfInt; simp
      exact qEq_trans (qEq_add (qOne_same_den hM) hm) qAdd_same_den
    have h2c : qEq (qAdd (qMul (qOfInt 2) amp.c0) qOne) ⟨2 * z 2 * (M : Int) + ((M * M : Nat) : Int), M * M, hM2⟩ := by
      have hm : qEq (qMul (qOfInt 2) amp.c0) ⟨2 * z 2 * (M : Int), M * M, hM2⟩ := by
        refine qEq_trans (qEq_mul (qEq_refl _) hc0_q) ?_
        unfold qEq qMul qOfInt; simp only [Nat.one_mul, Int.natCast_mul, Int.mul_assoc]
      exact qEq_trans (qEq_add hm (qOne_same_den hM2)) qAdd_same_den
    have hrhs : qEq (qAdd (qMul (qAdd qOne (qMul (qOfInt 2) amp.y0)) L) (qAdd (qMul (qOfInt 2) amp.c0) qOne))
                    ⟨((M : Int) + 2 * z 1) * z 0 + (2 * z 2 * (M : Int) + ((M * M : Nat) : Int)), M * M, hM2⟩ := by
      exact qEq_trans (qEq_add (qEq_mul h2y hL_q) h2c) qAdd_same_den
    refine qEq_trans hlhs (qEq_trans ?_ (qEq_symm hrhs))
    rw [qEq_same_den, Int.add_mul]
    have e1 : (M : Int) * z 0 = z 0 * (M : Int) := Int.mul_comm _ _
    have e2 : 2 * z 1 * z 0 = 2 * (z 1 * z 0) := Int.mul_assoc _ _ _
    have e3 : 2 * z 2 * (M : Int) = 2 * (z 2 * (M : Int)) := Int.mul_assoc _ _ _
    omega
  refine ⟨⟨hG_ruler, ?_⟩, hG_len_eq⟩
  intro y hy
  -- Step 1: Prefix `y` restricted to `0..nR-1` lies in `C(R)`.
  have hyR : InChamber nR R y := by
    refine ⟨⟨hy.1.1, fun i j hij hj => hy.1.2.1 i j hij (by omega),
             fun i j u v hij hj huv hv hne => hy.1.2.2 i j u v hij (by omega) huv (by omega) hne⟩, ?_⟩
    intro i j u v hij hj huv hv hlt
    have hi : i < nR := by omega
    have hu : u < nR := by omega
    have hGi : G i = R i := by dsimp only [G]; unfold glueRuler; simp [hi]
    have hGj : G j = R j := by dsimp only [G]; unfold glueRuler; simp [hj]
    have hGu : G u = R u := by dsimp only [G]; unfold glueRuler; simp [hu]
    have hGv : G v = R v := by dsimp only [G]; unfold glueRuler; simp [hv]
    rw [← hGi, ← hGj, ← hGu, ← hGv] at hlt
    exact hy.2 i j u v hij (by omega) huv (by omega) hlt
  have ⟨hR_le, hR_eq⟩ := hR.2 y hyR
  -- Step 2: Shifted suffix `yB i := y (nR + i) - y nR` lies in `C(B)`.
  let yB : Nat → Q := fun i => qSub (y (nR + i)) (y nR)
  obtain ⟨My, hMy, zy, hzy⟩ := exists_common_den (nR + nB) y
  have ⟨hzy0, hzy1, hzy2⟩ := isRuler_to_int (by omega) hy.1 hzy
  have hyB_z : ∀ i, i < nB → qEq (yB i) ⟨zy (nR + i) - zy nR, My, hMy⟩ := by
    intro i hi
    exact qEq_trans (qEq_sub (hzy (nR + i) (by omega)) (hzy nR (by have := amp.nB_ge; omega))) qSub_same_den
  have hyB_ruler : IsRuler nB yB := by
    refine isRuler_of_common_den (by have := amp.nB_ge; omega) hyB_z (by simp) ?_ ?_
    · intro i j hij hj
      have := hzy1 (nR + i) (nR + j) (by omega) (by omega); omega
    · intro i j u v hij hj huv hv hne
      have := hzy2 (nR + i) (nR + j) (nR + u) (nR + v) (by omega) (by omega) (by omega) (by omega) (by omega)
      have e : (zy (nR + j) - zy nR - (zy (nR + i) - zy nR) - (zy (nR + v) - zy nR - (zy (nR + u) - zy nR))) =
               (zy (nR + j) - zy (nR + i) - (zy (nR + v) - zy (nR + u))) := by omega
      rw [e]; exact this
  -- Also `G (nR + j) - G (nR + i) = B j - B i`
  obtain ⟨MG, hMG, zG, hzG⟩ := exists_common_den (nR + nB) G
  have hG_diff_B : ∀ i j, i < j → j < nB → qEq (qSub (G (nR + j)) (G (nR + i))) (qSub (B j) (B i)) := by
    intro i j hij hj
    have hni : ¬ (nR + i < nR) := by omega
    have hnj : ¬ (nR + j < nR) := by omega
    have hsi : nR + i - nR = i := by omega
    have hsj : nR + j - nR = j := by omega
    have hGi : G (nR + i) = qAdd (qAdd L (qAdd (B (nB - 1)) qOne)) (B i) := by
      dsimp only [G]; unfold glueRuler; simp only [hni, ↓reduceIte, hsi]; rfl
    have hGj : G (nR + j) = qAdd (qAdd L (qAdd (B (nB - 1)) qOne)) (B j) := by
      dsimp only [G]; unfold glueRuler; simp only [hnj, ↓reduceIte, hsj]; rfl
    rw [hGi, hGj]
    obtain ⟨MT, hMT, zT, hzT⟩ := exists_common_den 3 (fun k => match k with | 0 => qAdd L (qAdd (B (nB - 1)) qOne) | 1 => B i | _ => B j)
    have h0 := hzT 0 (by omega); simp only at h0
    have h1 := hzT 1 (by omega); simp only at h1
    have h2 := hzT 2 (by omega); simp only at h2
    have hlhs := qEq_trans (qEq_sub (qEq_trans (qEq_add h0 h2) qAdd_same_den) (qEq_trans (qEq_add h0 h1) qAdd_same_den)) qSub_same_den
    have hrhs := qEq_trans (qEq_sub h2 h1) qSub_same_den
    refine qEq_trans hlhs (qEq_trans ?_ (qEq_symm hrhs))
    rw [qEq_same_den]; omega
  have hyB_ch : InChamber nB B yB := by
    refine ⟨hyB_ruler, ?_⟩
    intro i j u v hij hj huv hv hlt
    have hltG : qLt (qSub (G (nR + j)) (G (nR + i))) (qSub (G (nR + v)) (G (nR + u))) :=
      qEq_congr_qLt (qEq_symm (hG_diff_B i j hij hj)) (qEq_symm (hG_diff_B u v huv hv)) hlt
    have hch := hy.2 (nR + i) (nR + j) (nR + u) (nR + v) (by omega) (by omega) (by omega) (by omega) hltG
    have h1 : qEq (qSub (yB j) (yB i)) (qSub (y (nR + j)) (y (nR + i))) := by
      have ha := qEq_trans (qEq_sub (hyB_z j hj) (hyB_z i (by omega))) qSub_same_den
      have hb := qEq_trans (qEq_sub (hzy (nR + j) (by omega)) (hzy (nR + i) (by omega))) qSub_same_den
      refine qEq_trans ha (qEq_trans ?_ (qEq_symm hb)); rw [qEq_same_den]; omega
    have h2 : qEq (qSub (yB v) (yB u)) (qSub (y (nR + v)) (y (nR + u))) := by
      have ha := qEq_trans (qEq_sub (hyB_z v hv) (hyB_z u (by omega))) qSub_same_den
      have hb := qEq_trans (qEq_sub (hzy (nR + v) (by omega)) (hzy (nR + u) (by omega))) qSub_same_den
      refine qEq_trans ha (qEq_trans ?_ (qEq_symm hb)); rw [qEq_same_den]; omega
    exact qEq_congr_qLe (qEq_refl qOne) (qEq_symm (qEq_sub h2 h1)) hch
  have ⟨hB_dual_le, hB_dual_eq⟩ := amp.block_dual L hL_min yB hyB_ch
  -- Step 3: Boundary row `y(nR + t0 + 1) - y(nR + t0) >= y(nR - 1) + 1`,
  -- and bridge row `y(nR) - y(nR - 1) >= y(nR + nB - 1) - y(nR) + 1`!
  have h_bdry_lt : qLt (qSub (G (nR - 1)) (G 0)) (qSub (G (nR + (amp.t0 + 1))) (G (nR + amp.t0))) := by
    have hG0 : G 0 = R 0 := by
      have h0 : 0 < nR := by omega
      dsimp only [G]; unfold glueRuler; simp [h0]
    have hGR : G (nR - 1) = R (nR - 1) := by
      have h1 : nR - 1 < nR := by omega
      dsimp only [G]; unfold glueRuler; simp [h1]
    have h1 : qEq (qSub (G (nR - 1)) (G 0)) L := by
      rw [hG0, hGR]
      refine qEq_trans (qEq_sub (qEq_refl L) hR.1.1) ?_
      unfold qEq qSub qZero; simp
    have h2 := hG_diff_B amp.t0 (amp.t0 + 1) (by omega) amp.t0_lt
    have h3 : qLe (qAdd L qOne) (qSub (B (amp.t0 + 1)) (B amp.t0)) := hB_dmin amp.t0 (amp.t0 + 1) (by omega) amp.t0_lt
    have hlt_L : qLt L (qAdd L qOne) := by
      unfold qLt qAdd qOne
      simp only [Int.natCast_mul, Int.natCast_one, Int.mul_one, Int.one_mul, Int.add_mul]
      have := Int.mul_pos (q_den_int_pos L) (q_den_int_pos L)
      omega
    exact qEq_congr_qLt (qEq_symm h1) (qEq_symm h2) (qLt_of_qLt_of_qLe hlt_L h3)
  have h_bdry : qLe (qAdd (y (nR - 1)) qOne) (qSub (yB (amp.t0 + 1)) (yB amp.t0)) := by
    have hch := hy.2 0 (nR - 1) (nR + amp.t0) (nR + (amp.t0 + 1)) (by omega) (by omega) (by omega) (by have := amp.t0_lt; omega) h_bdry_lt
    have h1 : qEq (qSub (y (nR - 1)) (y 0)) ⟨zy (nR - 1), My, hMy⟩ := by
      refine qEq_trans (qEq_sub (hzy (nR - 1) (by omega)) (hzy 0 (by omega))) (qEq_trans qSub_same_den ?_)
      rw [qEq_same_den]; omega
    have h2 : qEq (qSub (y (nR + (amp.t0 + 1))) (y (nR + amp.t0))) ⟨zy (nR + (amp.t0 + 1)) - zy (nR + amp.t0), My, hMy⟩ :=
      qEq_trans (qEq_sub (hzy (nR + (amp.t0 + 1)) (by have := amp.t0_lt; omega)) (hzy (nR + amp.t0) (by have := amp.t0_lt; omega))) qSub_same_den
    have hint : (My : Int) ≤ (zy (nR + (amp.t0 + 1)) - zy (nR + amp.t0)) - zy (nR - 1) := by
      exact qLe_same_den.mp (qEq_congr_qLe (qOne_same_den hMy) (qEq_trans (qEq_sub h2 h1) qSub_same_den) hch)
    have hlhs : qEq (qAdd (y (nR - 1)) qOne) ⟨zy (nR - 1) + (My : Int), My, hMy⟩ :=
      qEq_trans (qEq_add (hzy (nR - 1) (by omega)) (qOne_same_den hMy)) qAdd_same_den
    have hrhs : qEq (qSub (yB (amp.t0 + 1)) (yB amp.t0)) ⟨zy (nR + (amp.t0 + 1)) - zy (nR + amp.t0), My, hMy⟩ := by
      refine qEq_trans (qEq_sub (hyB_z (amp.t0 + 1) amp.t0_lt) (hyB_z amp.t0 (by have := amp.t0_lt; omega))) (qEq_trans qSub_same_den ?_)
      rw [qEq_same_den]; omega
    exact qEq_congr_qLe (qEq_symm hlhs) (qEq_symm hrhs) (qLe_same_den.mpr (by omega))
  have h_br_lt : qLt (qSub (G (nR + (nB - 1))) (G nR)) (qSub (G nR) (G (nR - 1))) := by
    have h1 : qEq (qSub (G (nR + (nB - 1))) (G nR)) (B (nB - 1)) := by
      have ha := hG_diff_B 0 (nB - 1) (by have := amp.nB_ge; omega) (by have := amp.nB_ge; omega)
      have hb : qEq (qSub (B (nB - 1)) (B 0)) (B (nB - 1)) := by
        refine qEq_trans (qEq_sub (qEq_refl _) hB_ruler.1) ?_; unfold qEq qSub qZero; simp
      simpa using qEq_trans ha hb
    have h2 : qEq (qSub (G nR) (G (nR - 1))) (qAdd (B (nB - 1)) qOne) := by
      have hGR : G (nR - 1) = L := by
        have h1 : nR - 1 < nR := by omega
        dsimp only [G]; unfold glueRuler; simp [h1]; rfl
      have hGn : G nR = qAdd (qAdd L (qAdd (B (nB - 1)) qOne)) (B 0) := by
        dsimp only [G]; unfold glueRuler; simp; rfl
      rw [hGR, hGn]
      refine qEq_trans (qEq_sub (qEq_add (qEq_refl _) hB_ruler.1) (qEq_refl L)) ?_
      obtain ⟨MT, hMT, zT, hzT⟩ := exists_common_den 2 (fun k => if k = 0 then L else qAdd (B (nB - 1)) qOne)
      have h0 := hzT 0 (by omega); simp only [↓reduceIte] at h0
      have h1' := hzT 1 (by omega); simp only [Nat.one_ne_zero, ↓reduceIte] at h1'
      have ha := qEq_trans (qEq_add (qEq_trans (qEq_add h0 h1') qAdd_same_den) (qZero_same_den hMT)) qAdd_same_den
      have hb := qEq_trans (qEq_sub ha h0) qSub_same_den
      refine qEq_trans hb (qEq_trans ?_ (qEq_symm h1'))
      rw [qEq_same_den]; omega
    have hlt_B : qLt (B (nB - 1)) (qAdd (B (nB - 1)) qOne) := by
      unfold qLt qAdd qOne
      simp only [Int.natCast_mul, Int.natCast_one, Int.mul_one, Int.one_mul, Int.add_mul]
      have := Int.mul_pos (q_den_int_pos (B (nB - 1))) (q_den_int_pos (B (nB - 1)))
      omega
    exact qEq_congr_qLt (qEq_symm h1) (qEq_symm h2) hlt_B
  have h_br_int : (My : Int) ≤ (zy nR - zy (nR - 1)) - (zy (nR + (nB - 1)) - zy nR) := by
    have hch := hy.2 nR (nR + (nB - 1)) (nR - 1) nR (by have := amp.nB_ge; omega) (by have := amp.nB_ge; omega) (by omega) (by have := amp.nB_ge; omega) h_br_lt
    have h1 := qEq_trans (qEq_sub (hzy (nR + (nB - 1)) (by have := amp.nB_ge; omega)) (hzy nR (by have := amp.nB_ge; omega))) qSub_same_den
    have h2 := qEq_trans (qEq_sub (hzy nR (by have := amp.nB_ge; omega)) (hzy (nR - 1) (by omega))) qSub_same_den
    exact qLe_same_den.mp (qEq_congr_qLe (qOne_same_den hMy) (qEq_trans (qEq_sub h2 h1) qSub_same_den) hch)
  -- Step 4: Chain all four inequalities in common denominator `M_all`!
  obtain ⟨Ma, hMa, za, hza⟩ := exists_common_den 6 (fun k => match k with
    | 0 => L | 1 => amp.y0 | 2 => amp.c0
    | 3 => y (nR - 1) | 4 => yB (nB - 1) | _ => qSub (yB (amp.t0 + 1)) (yB amp.t0))
  have ha0 := hza 0 (by omega); simp only at ha0
  have ha1 := hza 1 (by omega); simp only at ha1
  have ha2 := hza 2 (by omega); simp only at ha2
  have ha3 := hza 3 (by omega); simp only at ha3
  have ha4 := hza 4 (by omega); simp only at ha4
  have ha5 := hza 5 (by omega); simp only at ha5
  have hy0_int_pos : (0 : Int) < za 1 := by
    have := qEq_congr_qLt (qZero_same_den hMa) ha1 amp.y0_pos
    exact qLt_same_den.mp this
  -- (a) `za 0 <= za 3` (from `hR_le : L <= y(nR-1)`)
  have hineq_R : za 0 ≤ za 3 := qLe_same_den.mp (qEq_congr_qLe ha0 ha3 hR_le)
  -- (b) `za 3 + Ma <= za 5` (from `h_bdry`)
  have hineq_bdry : za 3 + (Ma : Int) ≤ za 5 := by
    have hl := qEq_trans (qEq_add ha3 (qOne_same_den hMa)) qAdd_same_den
    exact qLe_same_den.mp (qEq_congr_qLe hl ha5 h_bdry)
  -- (c) `za 2 * Ma + za 1 * (za 5 - Ma) <= za 4 * Ma` (from `hB_dual_le`)
  have hineq_dual : za 2 * (Ma : Int) + za 1 * (za 5 - (Ma : Int)) ≤ za 4 * (Ma : Int) := by
    have hMa2 : 0 < Ma * Ma := Nat.mul_pos hMa hMa
    have hsub1 : qEq (qSub (qSub (yB (amp.t0 + 1)) (yB amp.t0)) qOne) ⟨za 5 - (Ma : Int), Ma, hMa⟩ :=
      qEq_trans (qEq_sub ha5 (qOne_same_den hMa)) qSub_same_den
    have hprod := qEq_mul ha1 hsub1
    have hc0_2 : qEq amp.c0 ⟨za 2 * (Ma : Int), Ma * Ma, hMa2⟩ := by
      refine qEq_trans ha2 ?_; unfold qEq; simp only [Int.natCast_mul]; rw [Int.mul_assoc]
    have hlhs := qEq_trans (qEq_add hc0_2 hprod) qAdd_same_den
    have hrhs : qEq (yB (nB - 1)) ⟨za 4 * (Ma : Int), Ma * Ma, hMa2⟩ := by
      refine qEq_trans ha4 ?_; unfold qEq; simp only [Int.natCast_mul]; rw [Int.mul_assoc]
    exact qLe_same_den.mp (qEq_congr_qLe hlhs hrhs hB_dual_le)
  -- (d) `y(nR + nB - 1) >= y(nR - 1) + 2 * yB(nB - 1) + 1`!
  have hbr_q : qLe (qAdd (qAdd (y (nR - 1)) (qMul (qOfInt 2) (yB (nB - 1)))) qOne) (y (nR + nB - 1)) := by
    have hidx : nR + nB - 1 = nR + (nB - 1) := by have := amp.nB_ge; omega
    rw [hidx]
    have hyB_last := hyB_z (nB - 1) (by have := amp.nB_ge; omega)
    have h2B : qEq (qMul (qOfInt 2) (yB (nB - 1))) ⟨2 * (zy (nR + (nB - 1)) - zy nR), My, hMy⟩ := by
      refine qEq_trans (qEq_mul (qEq_refl _) hyB_last) ?_; unfold qEq qMul qOfInt; simp
    have hsum1 := qEq_trans (qEq_add (hzy (nR - 1) (by omega)) h2B) qAdd_same_den
    have hsum2 := qEq_trans (qEq_add hsum1 (qOne_same_den hMy)) qAdd_same_den
    exact qEq_congr_qLe (qEq_symm hsum2) (qEq_symm (hzy (nR + (nB - 1)) (by have := amp.nB_ge; omega))) (qLe_same_den.mpr (by omega))
  -- Combine (a)-(d): `y(nR + nB - 1) >= G(nR + nB - 1)`!
  have hMa2 : 0 < Ma * Ma := Nat.mul_pos hMa hMa
  have hy_last_ge : qLe (G (nR + nB - 1)) (qAdd (qAdd (y (nR - 1)) (qMul (qOfInt 2) (yB (nB - 1)))) qOne) := by
    -- Express both in denominator `Ma * Ma`
    have hlhs : qEq (G (nR + nB - 1)) ⟨((Ma : Int) + 2 * za 1) * za 0 + (2 * za 2 * (Ma : Int) + ((Ma * Ma : Nat) : Int)), Ma * Ma, hMa2⟩ := by
      refine qEq_trans hG_len_eq ?_
      have h2y : qEq (qAdd qOne (qMul (qOfInt 2) amp.y0)) ⟨(Ma : Int) + 2 * za 1, Ma, hMa⟩ := by
        have hm : qEq (qMul (qOfInt 2) amp.y0) ⟨2 * za 1, Ma, hMa⟩ := by
          refine qEq_trans (qEq_mul (qEq_refl _) ha1) ?_; unfold qEq qMul qOfInt; simp
        exact qEq_trans (qEq_add (qOne_same_den hMa) hm) qAdd_same_den
      have h2c : qEq (qAdd (qMul (qOfInt 2) amp.c0) qOne) ⟨2 * za 2 * (Ma : Int) + ((Ma * Ma : Nat) : Int), Ma * Ma, hMa2⟩ := by
        have hm : qEq (qMul (qOfInt 2) amp.c0) ⟨2 * za 2 * (Ma : Int), Ma * Ma, hMa2⟩ := by
          refine qEq_trans (qEq_mul (qEq_refl _) ha2) ?_
          unfold qEq qMul qOfInt; simp only [Nat.one_mul, Int.natCast_mul, Int.mul_assoc]
        exact qEq_trans (qEq_add hm (qOne_same_den hMa2)) qAdd_same_den
      exact qEq_trans (qEq_add (qEq_mul h2y ha0) h2c) qAdd_same_den
    have hrhs : qEq (qAdd (qAdd (y (nR - 1)) (qMul (qOfInt 2) (yB (nB - 1)))) qOne)
                    ⟨za 3 * (Ma : Int) + 2 * za 4 * (Ma : Int) + ((Ma * Ma : Nat) : Int), Ma * Ma, hMa2⟩ := by
      have h3m : qEq (y (nR - 1)) ⟨za 3 * (Ma : Int), Ma * Ma, hMa2⟩ := by
        refine qEq_trans ha3 ?_; unfold qEq; simp only [Int.natCast_mul]; rw [Int.mul_assoc]
      have h4m : qEq (qMul (qOfInt 2) (yB (nB - 1))) ⟨2 * za 4 * (Ma : Int), Ma * Ma, hMa2⟩ := by
        refine qEq_trans (qEq_mul (qEq_refl _) ha4) ?_
        unfold qEq qMul qOfInt; simp only [Nat.one_mul, Int.natCast_mul, Int.mul_assoc]
      exact qEq_trans (qEq_add (qEq_trans (qEq_add h3m h4m) qAdd_same_den) (qOne_same_den hMa2)) qAdd_same_den
    refine qEq_congr_qLe (qEq_symm hlhs) (qEq_symm hrhs) (qLe_same_den.mpr ?_)
    have hm1 : za 0 * (Ma : Int) ≤ za 3 * (Ma : Int) := Int.mul_le_mul_of_nonneg_right hineq_R (by omega)
    have hm2 : za 1 * za 0 ≤ za 1 * za 3 := Int.mul_le_mul_of_nonneg_left hineq_R (by omega)
    have hm3 : za 1 * za 3 ≤ za 1 * (za 5 - (Ma : Int)) := Int.mul_le_mul_of_nonneg_left (by omega) (by omega)
    rw [Int.add_mul]
    have e1 : (Ma : Int) * za 0 = za 0 * (Ma : Int) := Int.mul_comm _ _
    have e2 : 2 * za 1 * za 0 = 2 * (za 1 * za 0) := Int.mul_assoc _ _ _
    have e3 : 2 * za 2 * (Ma : Int) = 2 * (za 2 * (Ma : Int)) := Int.mul_assoc _ _ _
    have e4 : 2 * za 4 * (Ma : Int) = 2 * (za 4 * (Ma : Int)) := Int.mul_assoc _ _ _
    omega
  refine ⟨qLe_trans hy_last_ge hbr_q, ?_⟩
  intro heq_final
  -- Equality forces tightness of EVERY step (a)-(d)!
  have heq_mid : qEq (G (nR + nB - 1)) (qAdd (qAdd (y (nR - 1)) (qMul (qOfInt 2) (yB (nB - 1)))) qOne) :=
    qLe_antisymm hy_last_ge (qEq_congr_qLe (qEq_refl _) heq_final hbr_q)
  have heq_br : qEq (y (nR + nB - 1)) (qAdd (qAdd (y (nR - 1)) (qMul (qOfInt 2) (yB (nB - 1)))) qOne) :=
    qEq_trans heq_final heq_mid
  -- Re-extract the integer equality from `heq_mid`:
  have heq_mid_int : ((Ma : Int) + 2 * za 1) * za 0 + (2 * za 2 * (Ma : Int) + ((Ma * Ma : Nat) : Int)) =
                     za 3 * (Ma : Int) + 2 * za 4 * (Ma : Int) + ((Ma * Ma : Nat) : Int) := by
    have hlhs : qEq (G (nR + nB - 1)) ⟨((Ma : Int) + 2 * za 1) * za 0 + (2 * za 2 * (Ma : Int) + ((Ma * Ma : Nat) : Int)), Ma * Ma, hMa2⟩ := by
      refine qEq_trans hG_len_eq ?_
      have h2y : qEq (qAdd qOne (qMul (qOfInt 2) amp.y0)) ⟨(Ma : Int) + 2 * za 1, Ma, hMa⟩ := by
        have hm : qEq (qMul (qOfInt 2) amp.y0) ⟨2 * za 1, Ma, hMa⟩ := by
          refine qEq_trans (qEq_mul (qEq_refl _) ha1) ?_; unfold qEq qMul qOfInt; simp
        exact qEq_trans (qEq_add (qOne_same_den hMa) hm) qAdd_same_den
      have h2c : qEq (qAdd (qMul (qOfInt 2) amp.c0) qOne) ⟨2 * za 2 * (Ma : Int) + ((Ma * Ma : Nat) : Int), Ma * Ma, hMa2⟩ := by
        have hm : qEq (qMul (qOfInt 2) amp.c0) ⟨2 * za 2 * (Ma : Int), Ma * Ma, hMa2⟩ := by
          refine qEq_trans (qEq_mul (qEq_refl _) ha2) ?_
          unfold qEq qMul qOfInt; simp only [Nat.one_mul, Int.natCast_mul, Int.mul_assoc]
        exact qEq_trans (qEq_add hm (qOne_same_den hMa2)) qAdd_same_den
      exact qEq_trans (qEq_add (qEq_mul h2y ha0) h2c) qAdd_same_den
    have hrhs : qEq (qAdd (qAdd (y (nR - 1)) (qMul (qOfInt 2) (yB (nB - 1)))) qOne)
                    ⟨za 3 * (Ma : Int) + 2 * za 4 * (Ma : Int) + ((Ma * Ma : Nat) : Int), Ma * Ma, hMa2⟩ := by
      have h3m : qEq (y (nR - 1)) ⟨za 3 * (Ma : Int), Ma * Ma, hMa2⟩ := by
        refine qEq_trans ha3 ?_; unfold qEq; simp only [Int.natCast_mul]; rw [Int.mul_assoc]
      have h4m : qEq (qMul (qOfInt 2) (yB (nB - 1))) ⟨2 * za 4 * (Ma : Int), Ma * Ma, hMa2⟩ := by
        refine qEq_trans (qEq_mul (qEq_refl _) ha4) ?_
        unfold qEq qMul qOfInt; simp only [Nat.one_mul, Int.natCast_mul, Int.mul_assoc]
      exact qEq_trans (qEq_add (qEq_trans (qEq_add h3m h4m) qAdd_same_den) (qOne_same_den hMa2)) qAdd_same_den
    exact qEq_same_den.mp (qEq_trans (qEq_symm hlhs) (qEq_trans heq_mid hrhs))
  have hm1 : za 0 * (Ma : Int) ≤ za 3 * (Ma : Int) := Int.mul_le_mul_of_nonneg_right hineq_R (by omega)
  have hm2 : za 1 * za 0 ≤ za 1 * za 3 := Int.mul_le_mul_of_nonneg_left hineq_R (by omega)
  have hm3 : za 1 * za 3 ≤ za 1 * (za 5 - (Ma : Int)) := Int.mul_le_mul_of_nonneg_left (by omega) (by omega)
  have htight_all : za 0 = za 3 ∧ za 5 = za 0 + (Ma : Int) ∧ za 4 * (Ma : Int) = za 2 * (Ma : Int) + za 1 * za 0 := by
    rw [Int.add_mul] at heq_mid_int
    have e1 : (Ma : Int) * za 0 = za 0 * (Ma : Int) := Int.mul_comm _ _
    have e2 : 2 * za 1 * za 0 = 2 * (za 1 * za 0) := Int.mul_assoc _ _ _
    have e3 : 2 * za 2 * (Ma : Int) = 2 * (za 2 * (Ma : Int)) := Int.mul_assoc _ _ _
    have e4 : 2 * za 4 * (Ma : Int) = 2 * (za 4 * (Ma : Int)) := Int.mul_assoc _ _ _
    have h03 : za 0 * (Ma : Int) = za 3 * (Ma : Int) := by omega
    have hz03 : za 0 = za 3 := Int.eq_of_mul_eq_mul_right (by omega) h03
    have h15 : za 1 * za 3 = za 1 * (za 5 - (Ma : Int)) := by omega
    have hz5 : za 5 - (Ma : Int) = za 3 := (Int.eq_of_mul_eq_mul_left (by omega) h15).symm
    have hz4 : za 4 * (Ma : Int) = za 2 * (Ma : Int) + za 1 * (za 5 - (Ma : Int)) := by omega
    rw [hz5, ← hz03] at hz4
    exact ⟨hz03, by omega, hz4⟩
  have hyR_eq_all : ∀ i, i < nR → qEq (y i) (R i) :=
    hR_eq (qEq_trans ha3 (qEq_trans (by rw [← htight_all.1]; exact qEq_refl _) (qEq_symm ha0)))
  have hyB_eq_all : ∀ j, j < nB → qEq (yB j) (B j) := by
    refine hB_dual_eq ?_ ?_
    · have hc0_2 : qEq amp.c0 ⟨za 2 * (Ma : Int), Ma * Ma, hMa2⟩ := by
        refine qEq_trans ha2 ?_; unfold qEq; simp only [Int.natCast_mul]; rw [Int.mul_assoc]
      have hrhs := qEq_trans (qEq_add hc0_2 (qEq_mul ha1 ha0)) qAdd_same_den
      have hlhs : qEq (yB (nB - 1)) ⟨za 4 * (Ma : Int), Ma * Ma, hMa2⟩ := by
        refine qEq_trans ha4 ?_; unfold qEq; simp only [Int.natCast_mul]; rw [Int.mul_assoc]
      exact qEq_trans hlhs (qEq_trans (by rw [htight_all.2.2]; exact qEq_refl _) (qEq_symm hrhs))
    · have hrhs := qEq_trans (qEq_add ha0 (qOne_same_den hMa)) qAdd_same_den
      exact qEq_trans ha5 (qEq_trans (by rw [htight_all.2.1]; exact qEq_refl _) (qEq_symm hrhs))
  -- Also `y nR = L + L(B) + 1` from `heq_br`!
  have hynR_eq : qEq (y nR) (qAdd L (qAdd (B (nB - 1)) qOne)) := by
    have hidx : nR + nB - 1 = nR + (nB - 1) := by have := amp.nB_ge; omega
    rw [hidx] at heq_br
    have hyB_last := hyB_z (nB - 1) (by have := amp.nB_ge; omega)
    have h2B : qEq (qMul (qOfInt 2) (yB (nB - 1))) ⟨2 * (zy (nR + (nB - 1)) - zy nR), My, hMy⟩ := by
      refine qEq_trans (qEq_mul (qEq_refl _) hyB_last) ?_; unfold qEq qMul qOfInt; simp
    have hrhs := qEq_trans (qEq_add (qEq_trans (qEq_add (hzy (nR - 1) (by omega)) h2B) qAdd_same_den) (qOne_same_den hMy)) qAdd_same_den
    have heq_br_int : zy (nR + (nB - 1)) = zy (nR - 1) + 2 * (zy (nR + (nB - 1)) - zy nR) + (My : Int) :=
      qEq_same_den.mp (qEq_trans (qEq_symm (hzy (nR + (nB - 1)) (by have := amp.nB_ge; omega))) (qEq_trans heq_br hrhs))
    have hynR_y : qEq (y nR) (qAdd (y (nR - 1)) (qAdd (yB (nB - 1)) qOne)) := by
      have ha := qEq_trans (qEq_add (hzy (nR - 1) (by omega)) (qEq_trans (qEq_add hyB_last (qOne_same_den hMy)) qAdd_same_den)) qAdd_same_den
      refine qEq_trans (hzy nR (by have := amp.nB_ge; omega)) (qEq_trans ?_ (qEq_symm ha))
      rw [qEq_same_den]; omega
    exact qEq_trans hynR_y (qEq_add (hyR_eq_all (nR - 1) (by omega)) (qEq_add (hyB_eq_all (nB - 1) (by have := amp.nB_ge; omega)) (qEq_refl qOne)))
  intro i hi
  by_cases hlt : i < nR
  · dsimp only [G]; unfold glueRuler; simp only [hlt, ↓reduceIte]; exact hyR_eq_all i hlt
  · dsimp only [G]; unfold glueRuler; simp only [hlt, ↓reduceIte]
    have hyi : qEq (y i) (qAdd (y nR) (yB (i - nR))) := by
      have hj : nR + (i - nR) = i := by omega
      have h1 := hyB_z (i - nR) (by omega)
      rw [hj] at h1
      have h2 := qEq_trans (qEq_add (hzy nR (by have := amp.nB_ge; omega)) h1) qAdd_same_den
      refine qEq_trans (hzy i hi) (qEq_trans ?_ (qEq_symm h2))
      rw [qEq_same_den]; omega
    exact qEq_trans hyi (qEq_add hynR_eq (hyB_eq_all (i - nR) (by omega)))

/-! ### Section 6: Lemma 3 & Theorem 3 — Universal Block-Decoupling & Quadratic-Length Non-Integral Families -/

/-- Rational trichotomy from `qLe`: either `qEq` or strict `qLt`. -/
theorem qLe_iff_qEq_or_qLt {a b : Q} (h : qLe a b) : qEq a b ∨ qLt a b := by
  unfold qLe at h; unfold qEq qLt; omega

/-- Helper: integer ruler marks are nondecreasing on `0 ≤ i ≤ j < n`. -/
theorem ruler_int_mono {n M : Nat} {z : Nat → Int}
    (h1 : ∀ i j, i < j → j < n → (M : Int) ≤ z j - z i)
    (hM : 0 < M) {i j : Nat} (hij : i ≤ j) (hj : j < n) : z i ≤ z j := by
  by_cases heq : i = j
  · subst heq; omega
  · have := h1 i j (by omega) hj; omega

/-- Helper: if every pair in `B` is at least `L_A + 1`, then `G = glueRuler nA A B (B (nB-1))`
    partitions differences into three strictly separated bands and orders Band 3 lexicographically by `(j, -i)`. -/
theorem glueRuler_band_order {nA nB : Nat} {A B : Nat → Q}
    (hnA : 2 ≤ nA) (hnB : 2 ≤ nB)
    (hA : IsRuler nA A) (hB : IsRuler nB B)
    (hdmin : ∀ i j, i < j → j < nB → qLe (qAdd (A (nA - 1)) qOne) (qSub (B j) (B i))) :
    let G := glueRuler nA A B (B (nB - 1))
    -- (1) Band 1 < Band 2
    (∀ i j u v, i < j → j < nA → nA ≤ u → u < v → v < nA + nB →
      qLt (qSub (G j) (G i)) (qSub (G v) (G u))) ∧
    -- (2) Band 2 < Band 3
    (∀ i j u v, nA ≤ i → i < j → j < nA + nB → u < nA → nA ≤ v → v < nA + nB →
      qLt (qSub (G j) (G i)) (qSub (G v) (G u))) ∧
    -- (3) Band 1 < Band 3
    (∀ i j u v, i < j → j < nA → u < nA → nA ≤ v → v < nA + nB →
      qLt (qSub (G j) (G i)) (qSub (G v) (G u))) ∧
    -- (4) Within Band 3, `G j - G i < G v - G u` implies `j < v ∨ (j = v ∧ u < i)`
    (∀ i j u v, i < nA → nA ≤ j → j < nA + nB → u < nA → nA ≤ v → v < nA + nB →
      qLt (qSub (G j) (G i)) (qSub (G v) (G u)) → j < v ∨ (j = v ∧ u < i)) := by
  intro G
  obtain ⟨MA, hMA, zA, hzA⟩ := exists_common_den nA A
  obtain ⟨MB, hMB, zB, hzB⟩ := exists_common_den nB B
  have ⟨hzA0, hzA1, _⟩ := isRuler_to_int (by omega) hA hzA
  have ⟨hzB0, hzB1, _⟩ := isRuler_to_int (by omega) hB hzB
  let M := MA * MB
  have hM : 0 < M := Nat.mul_pos hMA hMB
  let xA : Nat → Int := fun i => zA i * (MB : Int)
  let xB : Nat → Int := fun i => zB i * (MA : Int)
  have hxA : ∀ i, i < nA → qEq (A i) ⟨xA i, M, hM⟩ := by
    intro i hi; refine qEq_trans (hzA i hi) ?_; unfold qEq; simp only [xA, M, Int.natCast_mul]; rw [Int.mul_assoc, Int.mul_comm (MA : Int) (MB : Int)]
  have hxB : ∀ i, i < nB → qEq (B i) ⟨xB i, M, hM⟩ := by
    intro i hi; refine qEq_trans (hzB i hi) ?_; unfold qEq; simp only [xB, M, Int.natCast_mul]; rw [Int.mul_assoc]
  have hxA0 : xA 0 = 0 := by dsimp only [xA]; rw [hzA0]; simp
  have hxB0 : xB 0 = 0 := by dsimp only [xB]; rw [hzB0]; simp
  have hxA1 : ∀ i j, i < j → j < nA → (M : Int) ≤ xA j - xA i := by
    intro i j hij hj
    have := Int.mul_le_mul_of_nonneg_right (hzA1 i j hij hj) (by omega : (0 : Int) ≤ (MB : Int))
    dsimp only [xA, M]; rw [Int.natCast_mul]; rw [Int.sub_mul] at this; exact this
  have hxB1 : ∀ i j, i < j → j < nB → (M : Int) ≤ xB j - xB i := by
    intro i j hij hj
    have := Int.mul_le_mul_of_nonneg_right (hzB1 i j hij hj) (by omega : (0 : Int) ≤ (MA : Int))
    dsimp only [xB, M]; rw [Int.natCast_mul, Int.mul_comm (MA : Int) (MB : Int)]; rw [Int.sub_mul] at this; exact this
  have hxA_mono : ∀ i j, i ≤ j → j < nA → xA i ≤ xA j := fun i j => ruler_int_mono hxA1 hM
  have hxB_mono : ∀ i j, i ≤ j → j < nB → xB i ≤ xB j := fun i j => ruler_int_mono hxB1 hM
  have hxB_dmin : ∀ i j, i < j → j < nB → xA (nA - 1) + (M : Int) ≤ xB j - xB i := by
    intro i j hij hj
    have h1 := hdmin i j hij hj
    have hlhs := qEq_trans (qEq_add (hxA (nA - 1) (by omega)) (qOne_same_den hM)) qAdd_same_den
    have hrhs := qEq_trans (qEq_sub (hxB j hj) (hxB i (by omega))) qSub_same_den
    exact qLe_same_den.mp (qEq_congr_qLe hlhs hrhs h1)
  let zG : Nat → Int := fun i => if i < nA then xA i else xA (nA - 1) + xB (nB - 1) + (M : Int) + xB (i - nA)
  have hzG : ∀ i, i < nA + nB → qEq (G i) ⟨zG i, M, hM⟩ := by
    intro i hi
    dsimp only [G, zG]; unfold glueRuler
    by_cases hlt : i < nA
    · simp only [hlt, ↓reduceIte]; exact hxA i hlt
    · simp only [hlt, ↓reduceIte]
      have h1 := qEq_trans (qEq_add (hxB (nB - 1) (by omega)) (qOne_same_den hM)) qAdd_same_den
      have h2 := qEq_trans (qEq_add (hxA (nA - 1) (by omega)) h1) qAdd_same_den
      have h3 := qEq_trans (qEq_add h2 (hxB (i - nA) (by omega))) qAdd_same_den
      refine qEq_trans h3 ?_; rw [qEq_same_den]; omega
  have hdiff_lt : ∀ i j u v, i < nA + nB → j < nA + nB → u < nA + nB → v < nA + nB →
      zG j - zG i < zG v - zG u → qLt (qSub (G j) (G i)) (qSub (G v) (G u)) := by
    intro i j u v hi hj hu hv hlt
    have h1 := qEq_trans (qEq_sub (hzG j hj) (hzG i hi)) qSub_same_den
    have h2 := qEq_trans (qEq_sub (hzG v hv) (hzG u hu)) qSub_same_den
    exact qEq_congr_qLt (qEq_symm h1) (qEq_symm h2) (qLt_same_den.mpr hlt)
  have hdiff_lt_inv : ∀ i j u v, i < nA + nB → j < nA + nB → u < nA + nB → v < nA + nB →
      qLt (qSub (G j) (G i)) (qSub (G v) (G u)) → zG j - zG i < zG v - zG u := by
    intro i j u v hi hj hu hv hlt
    have h1 := qEq_trans (qEq_sub (hzG j hj) (hzG i hi)) qSub_same_den
    have h2 := qEq_trans (qEq_sub (hzG v hv) (hzG u hu)) qSub_same_den
    exact qLt_same_den.mp (qEq_congr_qLt h1 h2 hlt)
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro i j u v hij hj hu huv hv
    refine hdiff_lt i j u v (by omega) (by omega) (by omega) hv ?_
    dsimp only [zG]
    have hi : i < nA := by omega
    have hnu : ¬ u < nA := by omega
    have hnv : ¬ v < nA := by omega
    simp only [hi, hj, hnu, hnv, ↓reduceIte]
    have h0i := hxA_mono 0 i (by omega) hi
    have hjA := hxA_mono j (nA - 1) (by omega) (by omega)
    have hBuv := hxB_dmin (u - nA) (v - nA) (by omega) (by omega)
    omega
  · intro i j u v hi hij hj hu hv hvb
    refine hdiff_lt i j u v (by omega) hj (by omega) hvb ?_
    dsimp only [zG]
    have hni : ¬ i < nA := by omega
    have hnj : ¬ j < nA := by omega
    have hnv : ¬ v < nA := by omega
    simp only [hni, hnj, hu, hnv, ↓reduceIte]
    have h0i := hxB_mono 0 (i - nA) (by omega) (by omega)
    have hjB := hxB_mono (j - nA) (nB - 1) (by omega) (by omega)
    have huA := hxA_mono u (nA - 1) (by omega) (by omega)
    have h0v := hxB_mono 0 (v - nA) (by omega) (by omega)
    omega
  · intro i j u v hij hj hu hv hvb
    refine hdiff_lt i j u v (by omega) (by omega) (by omega) hvb ?_
    dsimp only [zG]
    have hi : i < nA := by omega
    have hnv : ¬ v < nA := by omega
    simp only [hi, hj, hu, hnv, ↓reduceIte]
    have h0i := hxA_mono 0 i (by omega) hi
    have hjA := hxA_mono j (nA - 1) (by omega) (by omega)
    have huA := hxA_mono u (nA - 1) (by omega) (by omega)
    have h0v := hxB_mono 0 (v - nA) (by omega) (by omega)
    have hB01 := hxB_dmin 0 (nB - 1) (by omega) (by omega)
    omega
  · intro i j u v hi hj hjb hu hv hvb hlt
    have hltz := hdiff_lt_inv i j u v (by omega) hjb (by omega) hvb hlt
    dsimp only [zG] at hltz
    have hnj : ¬ j < nA := by omega
    have hnv : ¬ v < nA := by omega
    simp only [hi, hnj, hu, hnv, ↓reduceIte] at hltz
    by_cases hjv : j < v
    · exact Or.inl hjv
    · by_cases heq : j = v
      · subst heq
        by_cases hui : u < i
        · exact Or.inr ⟨rfl, hui⟩
        · have := hxA_mono i u (by omega) hu; omega
      · have hvj : v < j := by omega
        have hBvj := hxB_dmin (v - nA) (j - nA) (by omega) (by omega)
        have hiA := hxA_mono i (nA - 1) (by omega) (by omega)
        have h0u := hxA_mono 0 u (by omega) hu
        omega

/-- Irreflexivity of `qLt`. -/
theorem qLt_irrefl {a : Q} (h : qLt a a) : False := by
  unfold qLt at h; omega

/-- Transitivity of `qLt`. -/
theorem qLt_trans {a b c : Q} (h1 : qLt a b) (h2 : qLt b c) : qLt a c := by
  unfold qLt at h1 h2 ⊢
  have hbd : (0 : Int) < (b.den : Int) := q_den_int_pos b
  have hcd : (0 : Int) < (c.den : Int) := q_den_int_pos c
  have had : (0 : Int) < (a.den : Int) := q_den_int_pos a
  have m1 : a.num * (b.den : Int) * (c.den : Int) < b.num * (a.den : Int) * (c.den : Int) :=
    Int.mul_lt_mul_of_pos_right h1 hcd
  have m2 : b.num * (c.den : Int) * (a.den : Int) < c.num * (b.den : Int) * (a.den : Int) :=
    Int.mul_lt_mul_of_pos_right h2 had
  have e1 : a.num * (b.den : Int) * (c.den : Int) = a.num * (c.den : Int) * (b.den : Int) := Int.mul_right_comm _ _ _
  have e2 : b.num * (a.den : Int) * (c.den : Int) = b.num * (c.den : Int) * (a.den : Int) := Int.mul_right_comm _ _ _
  have e3 : c.num * (b.den : Int) * (a.den : Int) = c.num * (a.den : Int) * (b.den : Int) := Int.mul_right_comm _ _ _
  exact Int.lt_of_mul_lt_mul_right (by omega : a.num * (c.den : Int) * (b.den : Int) < c.num * (a.den : Int) * (b.den : Int)) (by omega)

/-- Every valid ruler lies in its own chamber. -/
theorem inChamber_self {n : Nat} {P : Nat → Q} (hP : IsRuler n P) : InChamber n P P := by
  refine ⟨hP, ?_⟩
  intro i j u v hij hj huv hv hlt
  have hne : i ≠ u ∨ j ≠ v := by
    by_cases h1 : i = u
    · by_cases h2 : j = v
      · subst h1 h2; exact (qLt_irrefl hlt).elim
      · exact Or.inr h2
    · exact Or.inl h1
  have hsep := hP.2.2 i j u v hij hj huv hv hne
  obtain ⟨M, hM, z, hz⟩ := exists_common_den n P
  have h1 := qEq_trans (qEq_sub (hz j hj) (hz i (by omega))) qSub_same_den
  have h2 := qEq_trans (qEq_sub (hz v hv) (hz u (by omega))) qSub_same_den
  have hlt_z : z j - z i < z v - z u := qLt_same_den.mp (qEq_congr_qLt h1 h2 hlt)
  have hsub := qEq_trans (qEq_sub h1 h2) qSub_same_den
  have habs : qEq (qAbs (qSub (qSub (P j) (P i)) (qSub (P v) (P u))))
                  ⟨iabs ((z j - z i) - (z v - z u)), M, hM⟩ := by
    refine qEq_trans (qEq_abs hsub) ?_; unfold qEq qAbs iabs; split <;> simp
  have hge := qLe_same_den.mp (qEq_congr_qLe (qOne_same_den hM) habs hsep)
  have hpos : (M : Int) ≤ (z v - z u) - (z j - z i) := by unfold iabs at hge; split at hge <;> omega
  exact qEq_congr_qLe (qEq_symm (qOne_same_den hM)) (qEq_symm (qEq_trans (qEq_sub h2 h1) qSub_same_den)) (qLe_same_den.mpr hpos)

/-- Lemma 3 (Universal Block-Decoupling): Gluing a unique chamber optimum `A` onto ANY valid
    ruler `B` satisfying `d_min(B) >= L(A) + 1` with bridge gap `L(B) + 1` produces a valid
    `(nA + nB)`-mark chamber `C(G)` such that EVERY optimal point `y` on `C(G)` satisfies:
    (1) its prefix `0..nA-1` equals `A` identically (`∀ i < nA, qEq (y i) (A i)`), and
    (2) its total length satisfies `y(nA + nB - 1) <= L(A) + 2*L(B) + 1`. -/
theorem lemma3_universal_block_decoupling {nA nB : Nat} {A B : Nat → Q}
    (hnA : 2 ≤ nA) (hnB : 2 ≤ nB)
    (hA : UniqueChamberOpt nA A) (hB : IsRuler nB B)
    (hdmin : ∀ i j, i < j → j < nB → qLe (qAdd (A (nA - 1)) qOne) (qSub (B j) (B i))) :
    let G := glueRuler nA A B (B (nB - 1))
    IsRuler (nA + nB) G ∧
    (∀ y, InChamber (nA + nB) G y →
      (∀ w, InChamber (nA + nB) G w → qLe (y (nA + nB - 1)) (w (nA + nB - 1))) →
      (∀ i, i < nA → qEq (y i) (A i)) ∧
      qLe (y (nA + nB - 1)) (qAdd (A (nA - 1)) (qAdd (qMul (qOfInt 2) (B (nB - 1))) qOne))) := by
  intro G
  have hG_ruler : IsRuler (nA + nB) G := lemma2_gluing_isRuler hnA hnB hA.1 hB hdmin
  have ⟨hB12, hB23, hB13, hB33⟩ := glueRuler_band_order hnA hnB hA.1 hB hdmin
  refine ⟨hG_ruler, ?_⟩
  intro y hy hopt
  -- Length upper bound from `G ∈ C(G)`:
  have hG_in : InChamber (nA + nB) G G := inChamber_self hG_ruler
  have hlen_G : qEq (G (nA + nB - 1)) (qAdd (A (nA - 1)) (qAdd (qMul (qOfInt 2) (B (nB - 1))) qOne)) := by
    have hni : ¬ (nA + nB - 1 < nA) := by omega
    have hs : nA + nB - 1 - nA = nB - 1 := by omega
    have hGe : G (nA + nB - 1) = qAdd (qAdd (A (nA - 1)) (qAdd (B (nB - 1)) qOne)) (B (nB - 1)) := by
      dsimp only [G]; unfold glueRuler; simp only [hni, ↓reduceIte, hs]
    rw [hGe]
    obtain ⟨MT, hMT, zT, hzT⟩ := exists_common_den 2 (fun k => if k = 0 then A (nA - 1) else B (nB - 1))
    have h0 := hzT 0 (by omega); simp only [↓reduceIte] at h0
    have h1 := hzT 1 (by omega); simp only [Nat.one_ne_zero, ↓reduceIte] at h1
    have hlhs := qEq_trans (qEq_add (qEq_trans (qEq_add h0 (qEq_trans (qEq_add h1 (qOne_same_den hMT)) qAdd_same_den)) qAdd_same_den) h1) qAdd_same_den
    have h2b : qEq (qMul (qOfInt 2) (B (nB - 1))) ⟨2 * zT 1, MT, hMT⟩ := by
      refine qEq_trans (qEq_mul (qEq_refl _) h1) ?_; unfold qEq qMul qOfInt; simp
    have hrhs := qEq_trans (qEq_add h0 (qEq_trans (qEq_add h2b (qOne_same_den hMT)) qAdd_same_den)) qAdd_same_den
    refine qEq_trans hlhs (qEq_trans ?_ (qEq_symm hrhs)); rw [qEq_same_den]; omega
  have hlen_bound : qLe (y (nA + nB - 1)) (qAdd (A (nA - 1)) (qAdd (qMul (qOfInt 2) (B (nB - 1))) qOne)) :=
    qEq_congr_qLe (qEq_refl _) hlen_G (hopt G hG_in)
  refine ⟨?_, hlen_bound⟩
  -- Restrict `y` to `0..nA-1`: `y ∈ C(A)`, so `A(nA-1) <= y(nA-1)`.
  have hyA : InChamber nA A y := by
    refine ⟨⟨hy.1.1, fun i j hij hj => hy.1.2.1 i j hij (by omega),
             fun i j u v hij hj huv hv hne => hy.1.2.2 i j u v hij (by omega) huv (by omega) hne⟩, ?_⟩
    intro i j u v hij hj huv hv hlt
    have hi : i < nA := by omega
    have hu : u < nA := by omega
    have hGi : G i = A i := by dsimp only [G]; unfold glueRuler; simp [hi]
    have hGj : G j = A j := by dsimp only [G]; unfold glueRuler; simp [hj]
    have hGu : G u = A u := by dsimp only [G]; unfold glueRuler; simp [hu]
    have hGv : G v = A v := by dsimp only [G]; unfold glueRuler; simp [hv]
    rw [← hGi, ← hGj, ← hGu, ← hGv] at hlt
    exact hy.2 i j u v hij (by omega) huv (by omega) hlt
  have ⟨hA_le, hA_eq⟩ := hA.2 y hyA
  rcases qLe_iff_qEq_or_qLt hA_le with heqA | hltA
  · exact hA_eq (qEq_symm heqA)
  · -- Strict excess `A(nA-1) < y(nA-1)`: construct strictly shorter `y' ∈ C(G)`, contradicting `hopt`!
    exfalso
    obtain ⟨MA, hMA, zA, hzA⟩ := exists_common_den nA A
    obtain ⟨My, hMy, zy, hzy⟩ := exists_common_den (nA + nB) y
    have ⟨hzA0, hzA1, hzA2⟩ := isRuler_to_int (by omega) hA.1 hzA
    have ⟨hzy0, hzy1, hzy2⟩ := isRuler_to_int (by omega) hy.1 hzy
    let M := MA * My
    have hM : 0 < M := Nat.mul_pos hMA hMy
    let xA : Nat → Int := fun i => zA i * (My : Int)
    let xy : Nat → Int := fun i => zy i * (MA : Int)
    have hxA : ∀ i, i < nA → qEq (A i) ⟨xA i, M, hM⟩ := by
      intro i hi; refine qEq_trans (hzA i hi) ?_; unfold qEq; simp only [xA, M, Int.natCast_mul]; rw [Int.mul_assoc, Int.mul_comm (MA : Int) (My : Int)]
    have hxy : ∀ i, i < nA + nB → qEq (y i) ⟨xy i, M, hM⟩ := by
      intro i hi; refine qEq_trans (hzy i hi) ?_; unfold qEq; simp only [xy, M, Int.natCast_mul]; rw [Int.mul_assoc]
    have hxA0 : xA 0 = 0 := by dsimp only [xA]; rw [hzA0]; simp
    have hxy0 : xy 0 = 0 := by dsimp only [xy]; rw [hzy0]; simp
    have hxA1 : ∀ i j, i < j → j < nA → (M : Int) ≤ xA j - xA i := by
      intro i j hij hj
      have := Int.mul_le_mul_of_nonneg_right (hzA1 i j hij hj) (by omega : (0 : Int) ≤ (My : Int))
      dsimp only [xA, M]; rw [Int.natCast_mul]; rw [Int.sub_mul] at this; exact this
    have hxy1 : ∀ i j, i < j → j < nA + nB → (M : Int) ≤ xy j - xy i := by
      intro i j hij hj
      have := Int.mul_le_mul_of_nonneg_right (hzy1 i j hij hj) (by omega : (0 : Int) ≤ (MA : Int))
      dsimp only [xy, M]; rw [Int.natCast_mul, Int.mul_comm (MA : Int) (My : Int)]; rw [Int.sub_mul] at this; exact this
    have hxA_mono : ∀ i j, i ≤ j → j < nA → xA i ≤ xA j := fun i j => ruler_int_mono hxA1 hM
    have hxy_mono : ∀ i j, i ≤ j → j < nA + nB → xy i ≤ xy j := fun i j => ruler_int_mono hxy1 hM
    have hxA2 : ∀ i j u v, i < j → j < nA → u < v → v < nA → (i ≠ u ∨ j ≠ v) →
        (M : Int) ≤ iabs ((xA j - xA i) - (xA v - xA u)) := by
      intro i j u v hij hj huv hv hne
      have hm := Int.mul_le_mul_of_nonneg_right (hzA2 i j u v hij hj huv hv hne) (by omega : (0 : Int) ≤ (My : Int))
      rw [← iabs_mul_nonneg (by omega : (0 : Int) ≤ (My : Int))] at hm
      dsimp only [xA, M]; rw [Int.natCast_mul]
      have e : (zA j - zA i - (zA v - zA u)) * (My : Int) = (zA j * ↑My - zA i * ↑My) - (zA v * ↑My - zA u * ↑My) := by
        simp only [Int.sub_mul]
      rw [e] at hm; exact hm
    have hxy2 : ∀ i j u v, i < j → j < nA + nB → u < v → v < nA + nB → (i ≠ u ∨ j ≠ v) →
        (M : Int) ≤ iabs ((xy j - xy i) - (xy v - xy u)) := by
      intro i j u v hij hj huv hv hne
      have hm := Int.mul_le_mul_of_nonneg_right (hzy2 i j u v hij hj huv hv hne) (by omega : (0 : Int) ≤ (MA : Int))
      rw [← iabs_mul_nonneg (by omega : (0 : Int) ≤ (MA : Int))] at hm
      dsimp only [xy, M]; rw [Int.natCast_mul, Int.mul_comm (MA : Int) (My : Int)]
      have e : (zy j - zy i - (zy v - zy u)) * (MA : Int) = (zy j * ↑MA - zy i * ↑MA) - (zy v * ↑MA - zy u * ↑MA) := by
        simp only [Int.sub_mul]
      rw [e] at hm; exact hm
    have hΔ_pos : xA (nA - 1) < xy (nA - 1) :=
      qLt_same_den.mp (qEq_congr_qLt (hxA (nA - 1) (by omega)) (hxy (nA - 1) (by omega)) hltA)
    -- Key chamber bounds from `y ∈ C(G)`:
    have hy_band2_ge : ∀ u v, nA ≤ u → u < v → v < nA + nB → xy (nA - 1) + (M : Int) ≤ xy v - xy u := by
      intro u v hu huv hv
      have hltG := hB12 0 (nA - 1) u v (by omega) (by omega) hu huv hv
      have hch := hy.2 0 (nA - 1) u v (by omega) (by omega) huv hv hltG
      have h1 := qEq_trans (qEq_sub (hxy (nA - 1) (by omega)) (hxy 0 (by omega))) qSub_same_den
      have h2 := qEq_trans (qEq_sub (hxy v hv) (hxy u (by omega))) qSub_same_den
      have hle := qLe_same_den.mp (qEq_congr_qLe (qOne_same_den hM) (qEq_trans (qEq_sub h2 h1) qSub_same_den) hch)
      omega
    have hy_bridge_ge : (xy (nA + nB - 1) - xy nA) + (M : Int) ≤ xy nA - xy (nA - 1) := by
      have hltG := hB23 nA (nA + nB - 1) (nA - 1) nA (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      have hch := hy.2 nA (nA + nB - 1) (nA - 1) nA (by omega) (by omega) (by omega) (by omega) hltG
      have h1 := qEq_trans (qEq_sub (hxy (nA + nB - 1) (by omega)) (hxy nA (by omega))) qSub_same_den
      have h2 := qEq_trans (qEq_sub (hxy nA (by omega)) (hxy (nA - 1) (by omega))) qSub_same_den
      have hle := qLe_same_den.mp (qEq_congr_qLe (qOne_same_den hM) (qEq_trans (qEq_sub h2 h1) qSub_same_den) hch)
      omega
    -- Define `y'` with integer marks `xy'` in denominator `M`:
    let xy' : Nat → Int := fun i => if i < nA then xA i else xy i - (xy (nA - 1) - xA (nA - 1))
    let y' : Nat → Q := fun i => ⟨xy' i, M, hM⟩
    -- Prove `y'` preserves ALL chamber inequalities `(M : Int) <= (xy' v - xy' u) - (xy' j - xy' i)` whenever `G j - G i < G v - G u`:
    have hy'_ch_int : ∀ i j u v, i < j → j < nA + nB → u < v → v < nA + nB →
        qLt (qSub (G j) (G i)) (qSub (G v) (G u)) →
        (M : Int) ≤ (xy' v - xy' u) - (xy' j - xy' i) := by
      intro i j u v hij hj huv hv hltG
      -- Split `(i,j)` into Band 1 (`j < nA`), Band 2 (`nA <= i`), Band 3 (`i < nA <= j`), and similarly `(u,v)`.
      by_cases hjA : j < nA
      · have hiA : i < nA := by omega
        by_cases hvA : v < nA
        · -- Band 1 vs Band 1: `y' = A`
          have huA : u < nA := by omega
          have hGi : G i = A i := by dsimp only [G]; unfold glueRuler; simp [hiA]
          have hGj : G j = A j := by dsimp only [G]; unfold glueRuler; simp [hjA]
          have hGu : G u = A u := by dsimp only [G]; unfold glueRuler; simp [huA]
          have hGv : G v = A v := by dsimp only [G]; unfold glueRuler; simp [hvA]
          rw [hGi, hGj, hGu, hGv] at hltG
          have hltA_int : xA j - xA i < xA v - xA u :=
            qLt_same_den.mp (qEq_congr_qLt (qEq_trans (qEq_sub (hxA j hjA) (hxA i hiA)) qSub_same_den)
                                           (qEq_trans (qEq_sub (hxA v hvA) (hxA u huA)) qSub_same_den) hltG)
          have hne : i ≠ u ∨ j ≠ v := by
            by_cases h1 : i = u
            · by_cases h2 : j = v
              · subst h1 h2; omega
              · exact Or.inr h2
            · exact Or.inl h1
          have hsep := hxA2 i j u v hij hjA huv hvA hne
          dsimp only [xy']; simp only [hiA, hjA, huA, hvA, ↓reduceIte]
          unfold iabs at hsep; split at hsep <;> omega
        · by_cases huA : u < nA
          · -- Band 1 vs Band 3
            dsimp only [xy']; simp only [hiA, hjA, huA, hvA, ↓reduceIte]
            have h0i := hxA_mono 0 i (by omega) hiA
            have hjA' := hxA_mono j (nA - 1) (by omega) (by omega)
            have huA' := hxA_mono u (nA - 1) (by omega) (by omega)
            have hnv := hxy_mono nA v (by omega) hv
            have hB2 := hy_band2_ge nA (nA + nB - 1) (by omega) (by omega) (by omega)
            omega
          · -- Band 1 vs Band 2
            dsimp only [xy']; simp only [hiA, hjA, huA, hvA, ↓reduceIte]
            have h0i := hxA_mono 0 i (by omega) hiA
            have hjA' := hxA_mono j (nA - 1) (by omega) (by omega)
            have hB2 := hy_band2_ge u v (by omega) huv hv
            omega
      · by_cases hiA : i < nA
        · -- `(i,j)` is in Band 3! Since Band 1 < Band 2 < Band 3, `(u,v)` MUST also be in Band 3!
          by_cases hvA : v < nA
          · exfalso; exact qLt_irrefl (qLt_trans hltG (hB13 u v i j huv hvA hiA (by omega) hj))
          · by_cases huA : u < nA
            · -- Band 3 vs Band 3!
              have hord := hB33 i j u v hiA (by omega) hj huA (by omega) hv hltG
              dsimp only [xy']; simp only [hiA, hjA, huA, hvA, ↓reduceIte]
              rcases hord with hjv | ⟨heq, hui⟩
              · have hB2 := hy_band2_ge j v (by omega) hjv hv
                have h0i := hxA_mono 0 i (by omega) hiA
                have huA' := hxA_mono u (nA - 1) (by omega) (by omega)
                omega
              · subst heq
                have := hxA1 u i hui hiA
                omega
            · exfalso; exact qLt_irrefl (qLt_trans hltG (hB23 u v i j (by omega) huv hv hiA (by omega) hj))
        · -- `(i,j)` is in Band 2! `(u,v)` must be Band 2 or Band 3!
          by_cases hvA : v < nA
          · exfalso; exact qLt_irrefl (qLt_trans hltG (hB12 u v i j huv hvA (by omega) hij hj))
          · by_cases huA : u < nA
            · -- Band 2 vs Band 3
              dsimp only [xy']; simp only [hiA, hjA, huA, hvA, ↓reduceIte]
              have hni := hxy_mono nA i (by omega) (by omega)
              have hjB := hxy_mono j (nA + nB - 1) (by omega) (by omega)
              have huA' := hxA_mono u (nA - 1) (by omega) (by omega)
              have hnv := hxy_mono nA v (by omega) hv
              omega
            · -- Band 2 vs Band 2: identical differences to `y`!
              have hch := hy.2 i j u v hij hj huv hv hltG
              have h1 := qEq_trans (qEq_sub (hxy j hj) (hxy i (by omega))) qSub_same_den
              have h2 := qEq_trans (qEq_sub (hxy v hv) (hxy u (by omega))) qSub_same_den
              have hle := qLe_same_den.mp (qEq_congr_qLe (qOne_same_den hM) (qEq_trans (qEq_sub h2 h1) qSub_same_den) hch)
              dsimp only [xy']; simp only [hiA, hjA, huA, hvA, ↓reduceIte]
              omega
    -- Deduce `IsRuler (nA + nB) y'` directly from `hy'_ch_int` + `hG_ruler`!
    have hy'_ruler : IsRuler (nA + nB) y' := by
      refine isRuler_of_common_den (by omega) (fun i _ => qEq_refl _) (by dsimp only [xy']; split; exact hxA0; omega) ?_ ?_
      · intro i j hij hj
        dsimp only [xy']
        by_cases hjA : j < nA
        · have hiA : i < nA := by omega
          simp only [hiA, hjA, ↓reduceIte]; exact hxA1 i j hij hjA
        · by_cases hiA : i < nA
          · simp only [hiA, hjA, ↓reduceIte]
            have hiA' := hxA_mono i (nA - 1) (by omega) (by omega)
            have hnj := hxy_mono (nA - 1) j (by omega) hj
            have hsep := hxy1 (nA - 1) j (by omega) hj
            omega
          · simp only [hiA, hjA, ↓reduceIte]
            have := hxy1 i j hij hj; omega
      · intro i j u v hij hj huv hv hne
        -- Since `G` is a valid ruler, either `G j - G i < G v - G u` or `G v - G u < G j - G i`!
        have hGsep := hG_ruler.2.2 i j u v hij hj huv hv hne
        obtain ⟨MG, hMG, zG, hzG⟩ := exists_common_den (nA + nB) G
        have h1 := qEq_trans (qEq_sub (hzG j hj) (hzG i (by omega))) qSub_same_den
        have h2 := qEq_trans (qEq_sub (hzG v hv) (hzG u (by omega))) qSub_same_den
        have hsub := qEq_trans (qEq_sub h1 h2) qSub_same_den
        have hge : (MG : Int) ≤ iabs ((zG j - zG i) - (zG v - zG u)) := by
          have habs : qEq (qAbs (qSub (qSub (G j) (G i)) (qSub (G v) (G u))))
                          ⟨iabs ((zG j - zG i) - (zG v - zG u)), MG, hMG⟩ := by
            refine qEq_trans (qEq_abs hsub) ?_; unfold qEq qAbs iabs; split <;> simp
          exact qLe_same_den.mp (qEq_congr_qLe (qOne_same_den hMG) habs hGsep)
        by_cases hlt : zG j - zG i < zG v - zG u
        · have hltG := qEq_congr_qLt (qEq_symm h1) (qEq_symm h2) (qLt_same_den.mpr hlt)
          have hpos := hy'_ch_int i j u v hij hj huv hv hltG
          unfold iabs; split <;> omega
        · have hgt : zG v - zG u < zG j - zG i := by unfold iabs at hge; split at hge <;> omega
          have hgtG := qEq_congr_qLt (qEq_symm h2) (qEq_symm h1) (qLt_same_den.mpr hgt)
          have hpos := hy'_ch_int u v i j huv hv hij hj hgtG
          unfold iabs; split <;> omega
    have hy'_in : InChamber (nA + nB) G y' := by
      refine ⟨hy'_ruler, ?_⟩
      intro i j u v hij hj huv hv hltG
      have hpos := hy'_ch_int i j u v hij hj huv hv hltG
      have h1 : qEq (qSub (y' j) (y' i)) ⟨xy' j - xy' i, M, hM⟩ := qSub_same_den
      have h2 : qEq (qSub (y' v) (y' u)) ⟨xy' v - xy' u, M, hM⟩ := qSub_same_den
      exact qEq_congr_qLe (qEq_symm (qOne_same_den hM)) (qEq_symm (qEq_trans (qEq_sub h2 h1) qSub_same_den)) (qLe_same_den.mpr hpos)
    have hle_opt := hopt y' hy'_in
    have hle_int := qLe_same_den.mp (qEq_congr_qLe (hxy (nA + nB - 1) (by omega)) (qEq_refl _) hle_opt)
    dsimp only [xy'] at hle_int
    have hnot : ¬ (nA + nB - 1 < nA) := by omega
    simp only [hnot, ↓reduceIte] at hle_int
    omega

/-! #### Chamber LP Vertex Attainment (`exists_chamber_min`, Notik Lemma 1) -/

/-- Exact negation congruence. -/
theorem qEq_neg {a b : Q} (h : qEq a b) : qEq (qNeg a) (qNeg b) := by
  unfold qEq at h; unfold qEq qNeg; simp only [Int.neg_mul]; omega

/-- Exact division `a / b` for strictly positive rational `b > 0`. -/
def qDivPos (a b : Q) (hb : qLt qZero b) : Q :=
  ⟨a.num * (b.den : Int), a.den * b.num.toNat,
    Nat.mul_pos a.den_pos (by unfold qLt qZero at hb; simp only [Int.zero_mul, Int.natCast_one, Int.mul_one] at hb; omega)⟩

theorem qDivPos_mul_cancel {a b : Q} (hb : qLt qZero b) :
    qEq (qMul (qDivPos a b hb) b) a := by
  have hbp : 0 < b.num := by unfold qLt qZero at hb; simp only [Int.zero_mul, Int.natCast_one, Int.mul_one] at hb; omega
  have htn : (b.num.toNat : Int) = b.num := by omega
  unfold qEq qMul qDivPos; simp only [Int.natCast_mul, htn]
  simp only [Int.mul_assoc]
  rw [Int.mul_left_comm (b.den : Int) b.num, Int.mul_comm (b.den : Int) (a.den : Int),
      Int.mul_left_comm b.num (a.den : Int)]

theorem qLe_qDivPos_iff {t a b : Q} (hb : qLt qZero b) :
    qLe t (qDivPos a b hb) ↔ qLe (qMul t b) a := by
  have hbp : 0 < b.num := by unfold qLt qZero at hb; simp only [Int.zero_mul, Int.natCast_one, Int.mul_one] at hb; omega
  have htn : (b.num.toNat : Int) = b.num := by omega
  have hbd : (0 : Int) < (b.den : Int) := q_den_int_pos b
  unfold qLe qMul qDivPos; simp only [Int.natCast_mul, htn]
  have e1 : t.num * ((a.den : Int) * b.num) * (b.den : Int) = t.num * b.num * (a.den : Int) * (b.den : Int) := by
    simp only [Int.mul_assoc]; rw [Int.mul_left_comm (a.den : Int) b.num]
  have e2 : a.num * (b.den : Int) * (t.den : Int) * (b.den : Int) = a.num * ((t.den : Int) * (b.den : Int)) * (b.den : Int) := by
    simp only [Int.mul_assoc]; rw [Int.mul_left_comm (b.den : Int) (t.den : Int)]
  constructor
  · intro h
    have h1 := Int.mul_le_mul_of_nonneg_right h (by omega : (0 : Int) ≤ (b.den : Int))
    rw [e1, e2] at h1
    exact Int.le_of_mul_le_mul_right h1 hbd
  · intro h
    have h1 := Int.mul_le_mul_of_nonneg_right h (by omega : (0 : Int) ≤ (b.den : Int))
    rw [← e1, ← e2] at h1
    exact Int.le_of_mul_le_mul_right h1 hbd

theorem qDivPos_nonneg {a b : Q} (ha : qLe qZero a) (hb : qLt qZero b) :
    qLe qZero (qDivPos a b hb) := by
  have hap : 0 ≤ a.num := by unfold qLe qZero at ha; simp only [Int.zero_mul, Int.natCast_one, Int.mul_one] at ha; omega
  unfold qLe qZero qDivPos; simp only [Int.zero_mul, Int.natCast_one, Int.mul_one]
  exact Int.mul_nonneg hap (by have := q_den_int_pos b; omega)

/-- Generate all ordered pairs `(i, j)` with `i < j < n`. -/
def pairsUpTo (n : Nat) : List (Nat × Nat) :=
  let rec goI : Nat → List (Nat × Nat)
    | 0 => []
    | j + 1 => goI j ++ (List.range j).map (fun i => (i, j))
  goI n

theorem mem_pairsUpTo_iff {n : Nat} {p : Nat × Nat} :
    p ∈ pairsUpTo n ↔ p.1 < p.2 ∧ p.2 < n := by
  unfold pairsUpTo
  induction n with
  | zero => simp [pairsUpTo.goI]
  | succ k ih =>
      simp only [pairsUpTo.goI, List.mem_append, List.mem_map, List.mem_range, ih]
      constructor
      · rintro (⟨h1, h2⟩ | ⟨i, hi, heq⟩)
        · exact ⟨h1, by omega⟩
        · subst heq; exact ⟨hi, by omega⟩
      · rintro ⟨h1, h2⟩
        by_cases hk : p.2 < k
        · exact Or.inl ⟨h1, hk⟩
        · right; refine ⟨p.1, by omega, ?_⟩; cases p; simp only at hk h2 ⊢; congr; omega

/-- Insertion sort by an integer key `f : α → Int`. -/
def insertBy {α : Type} (f : α → Int) (x : α) : List α → List α
  | [] => [x]
  | y :: ys => if f x ≤ f y then x :: y :: ys else y :: insertBy f x ys

def sortBy {α : Type} (f : α → Int) : List α → List α
  | [] => []
  | x :: xs => insertBy f x (sortBy f xs)

theorem mem_insertBy_iff {α : Type} (f : α → Int) (x a : α) (L : List α) :
    a ∈ insertBy f x L ↔ a = x ∨ a ∈ L := by
  induction L with
  | nil => simp [insertBy]
  | cons y ys ih =>
      unfold insertBy
      split
      · simp
      · simp only [List.mem_cons, ih]
        constructor
        · rintro (h1 | h2 | h3); exact Or.inr (Or.inl h1); exact Or.inl h2; exact Or.inr (Or.inr h3)
        · rintro (h1 | h2 | h3); exact Or.inr (Or.inl h1); exact Or.inl h2; exact Or.inr (Or.inr h3)

theorem mem_sortBy_iff {α : Type} (f : α → Int) (a : α) (L : List α) :
    a ∈ sortBy f L ↔ a ∈ L := by
  induction L with
  | nil => simp [sortBy]
  | cons x xs ih => simp [sortBy, mem_insertBy_iff, ih]

def IsSortedBy {α : Type} (f : α → Int) : List α → Prop
  | [] => True
  | [_] => True
  | x :: y :: rest => f x ≤ f y ∧ IsSortedBy f (y :: rest)

theorem isSortedBy_insertBy {α : Type} (f : α → Int) (x : α) (L : List α) (hL : IsSortedBy f L) :
    IsSortedBy f (insertBy f x L) := by
  induction L with
  | nil => trivial
  | cons y ys ih =>
      unfold insertBy
      split
      · rename_i hle; exact ⟨hle, hL⟩
      · rename_i hgt
        cases ys with
        | nil => exact ⟨by omega, trivial⟩
        | cons z zs =>
            have ih' := ih hL.2
            unfold insertBy at ih' ⊢
            by_cases hxz : f x ≤ f z
            · simp only [hxz, ↓reduceIte] at ih' ⊢; exact ⟨by omega, ih'⟩
            · simp only [hxz, ↓reduceIte] at ih' ⊢; exact ⟨hL.1, ih'⟩

theorem isSortedBy_sortBy {α : Type} (f : α → Int) (L : List α) :
    IsSortedBy f (sortBy f L) := by
  induction L with
  | nil => trivial
  | cons x xs ih => exact isSortedBy_insertBy f x (sortBy f xs) ih

theorem nodup_map_of_inj {α β : Type} (f : α → β) (hinj : ∀ a b, f a = f b → a = b) :
    ∀ L : List α, L.Nodup → (L.map f).Nodup
  | [], _ => List.nodup_nil
  | x :: xs, h => by
      have ⟨hx, hxs⟩ := List.nodup_cons.mp h
      refine List.nodup_cons.mpr ⟨?_, nodup_map_of_inj f hinj xs hxs⟩
      intro hmem
      rcases List.mem_map.mp hmem with ⟨y, hy, hfy⟩
      exact hx ((hinj y x hfy) ▸ hy)

theorem nodup_getD_inj {α : Type} (d0 : α) :
    ∀ (L : List α), L.Nodup → ∀ i j, i < L.length → j < L.length → L.getD i d0 = L.getD j d0 → i = j
  | [], _, _, _, hi, _, _ => by simp at hi
  | x :: xs, hnd, 0, 0, _, _, _ => rfl
  | x :: xs, hnd, 0, j + 1, _, hj, heq => by
      have ⟨hx, _⟩ := List.nodup_cons.mp hnd
      have hmem : xs.getD j d0 ∈ xs := by
        unfold List.getD; rw [List.getElem?_eq_getElem (by simp at hj; omega)]; simp
      simp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at heq
      unfold List.getD at hmem
      rw [← heq] at hmem; exact (hx hmem).elim
  | x :: xs, hnd, i + 1, 0, hi, _, heq => by
      have ⟨hx, _⟩ := List.nodup_cons.mp hnd
      have hmem : xs.getD i d0 ∈ xs := by
        unfold List.getD; rw [List.getElem?_eq_getElem (by simp at hi; omega)]; simp
      simp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at heq
      unfold List.getD at hmem
      rw [heq] at hmem; exact (hx hmem).elim
  | x :: xs, hnd, i + 1, j + 1, hi, hj, heq => by
      have ⟨_, hxs⟩ := List.nodup_cons.mp hnd
      have := nodup_getD_inj d0 xs hxs i j (by simp at hi; omega) (by simp at hj; omega) (by simpa [List.getD] using heq)
      omega

theorem nodup_pairsUpTo (n : Nat) : (pairsUpTo n).Nodup := by
  unfold pairsUpTo
  induction n with
  | zero => simp [pairsUpTo.goI]
  | succ k ih =>
      simp only [pairsUpTo.goI]
      rw [List.nodup_append]
      refine ⟨ih, ?_, ?_⟩
      · exact nodup_map_of_inj (fun i => (i, k)) (fun a b h => by injection h) (List.range k) List.nodup_range
      · intro p hp1 q hq2 heq
        subst heq
        have h1 : p.2 < k := by
          have := (mem_pairsUpTo_iff (n := k) (p := p)).mp hp1; exact this.2
        simp only [List.mem_map, List.mem_range] at hq2
        rcases hq2 with ⟨i, _, hi⟩
        subst hi; omega

theorem nodup_insertBy {α : Type} (f : α → Int) (x : α) (L : List α)
    (hx : x ∉ L) (hL : L.Nodup) : (insertBy f x L).Nodup := by
  induction L with
  | nil => simp [insertBy]
  | cons y ys ih =>
      unfold insertBy
      split
      · exact List.nodup_cons.mpr ⟨hx, hL⟩
      · have ⟨hy, hys⟩ := List.nodup_cons.mp hL
        have hx' : x ∉ ys := fun h => hx (List.mem_cons_of_mem y h)
        have hne : y ≠ x := fun h => hx (by subst h; exact List.mem_cons_self ..)
        exact List.nodup_cons.mpr ⟨fun h => by
          rw [mem_insertBy_iff] at h
          rcases h with h1 | h2
          · exact hne h1
          · exact hy h2, ih hx' hys⟩

theorem nodup_sortBy {α : Type} (f : α → Int) (L : List α) (hL : L.Nodup) :
    (sortBy f L).Nodup := by
  induction L with
  | nil => simp [sortBy]
  | cons x xs ih =>
      have ⟨hx, hxs⟩ := List.nodup_cons.mp hL
      exact nodup_insertBy f x (sortBy f xs) (fun h => hx ((mem_sortBy_iff f x xs).mp h)) (ih hxs)

theorem isSortedBy_getD_le {α : Type} (f : α → Int) (d0 : α) :
    ∀ (L : List α), IsSortedBy f L → ∀ r, r + 1 < L.length → f (L.getD r d0) ≤ f (L.getD (r + 1) d0)
  | [], _, _, hr => by simp at hr
  | [_], _, _, hr => by simp at hr
  | x :: y :: rest, hS, 0, _ => by simp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ]; exact hS.1
  | x :: y :: rest, hS, r + 1, hr => by
      have ih := isSortedBy_getD_le f d0 (y :: rest) hS.2 r (by simp at hr ⊢; omega)
      simpa [List.getD] using ih

/-- Rational adjacent chamber row `r` with respect to ordered difference list `ord`. -/
def chRow (ord : List (Nat × Nat)) (y : Nat → Q) (r : Nat) : Q :=
  match r with
  | 0 => qSub (y (ord.getD 0 (0, 0)).2) (y (ord.getD 0 (0, 0)).1)
  | r' + 1 =>
      qSub (qSub (y (ord.getD (r' + 1) (0, 0)).2) (y (ord.getD (r' + 1) (0, 0)).1))
           (qSub (y (ord.getD r' (0, 0)).2) (y (ord.getD r' (0, 0)).1))

/-- Linearity of `chRow`: `chRow ord (y + t*v) r = chRow ord y r + t * chRow ord v r`. -/
theorem chRow_add_mul (ord : List (Nat × Nat)) (y v : Nat → Q) (t : Q) (r : Nat) :
    qEq (chRow ord (fun i => qAdd (y i) (qMul t (v i))) r)
        (qAdd (chRow ord y r) (qMul t (chRow ord v r))) := by
  cases r with
  | zero =>
      unfold chRow
      let a := (ord.getD 0 (0, 0)).1; let b := (ord.getD 0 (0, 0)).2
      obtain ⟨M, hM, z, hz⟩ := exists_common_den 5 (fun k => match k with | 0 => y a | 1 => y b | 2 => v a | 3 => v b | _ => t)
      have h0 := hz 0 (by omega); simp only at h0
      have h1 := hz 1 (by omega); simp only at h1
      have h2 := hz 2 (by omega); simp only at h2
      have h3 := hz 3 (by omega); simp only at h3
      have h4 := hz 4 (by omega); simp only at h4
      have hM2 : 0 < M * M := Nat.mul_pos hM hM
      have hya : qEq (y a) ⟨z 0 * (M : Int), M * M, hM2⟩ := by refine qEq_trans h0 ?_; unfold qEq; simp only [Int.natCast_mul]; rw [Int.mul_assoc]
      have hyb : qEq (y b) ⟨z 1 * (M : Int), M * M, hM2⟩ := by refine qEq_trans h1 ?_; unfold qEq; simp only [Int.natCast_mul]; rw [Int.mul_assoc]
      have hlhs := qEq_trans (qEq_sub (qEq_trans (qEq_add hyb (qEq_mul h4 h3)) qAdd_same_den)
                                      (qEq_trans (qEq_add hya (qEq_mul h4 h2)) qAdd_same_den)) qSub_same_den
      have hrhs1 := qEq_trans (qEq_sub hyb hya) qSub_same_den
      have hrhs2 := qEq_mul h4 (qEq_trans (qEq_sub h3 h2) qSub_same_den)
      have hrhs := qEq_trans (qEq_add hrhs1 hrhs2) qAdd_same_den
      refine qEq_trans hlhs (qEq_trans ?_ (qEq_symm hrhs))
      rw [qEq_same_den]; simp only [Int.mul_sub]; omega
  | succ r' =>
      unfold chRow
      let a1 := (ord.getD r' (0, 0)).1; let b1 := (ord.getD r' (0, 0)).2
      let a2 := (ord.getD (r' + 1) (0, 0)).1; let b2 := (ord.getD (r' + 1) (0, 0)).2
      obtain ⟨M, hM, z, hz⟩ := exists_common_den 9 (fun k => match k with
        | 0 => y a1 | 1 => y b1 | 2 => y a2 | 3 => y b2
        | 4 => v a1 | 5 => v b1 | 6 => v a2 | 7 => v b2 | _ => t)
      have h0 := hz 0 (by omega); simp only at h0
      have h1 := hz 1 (by omega); simp only at h1
      have h2 := hz 2 (by omega); simp only at h2
      have h3 := hz 3 (by omega); simp only at h3
      have h4 := hz 4 (by omega); simp only at h4
      have h5 := hz 5 (by omega); simp only at h5
      have h6 := hz 6 (by omega); simp only at h6
      have h7 := hz 7 (by omega); simp only at h7
      have h8 := hz 8 (by omega); simp only at h8
      have hM2 : 0 < M * M := Nat.mul_pos hM hM
      have sc : ∀ idx qv, qEq qv ⟨z idx, M, hM⟩ → qEq qv ⟨z idx * (M : Int), M * M, hM2⟩ := by
        intro idx qv hq; refine qEq_trans hq ?_; unfold qEq; simp only [Int.natCast_mul]; rw [Int.mul_assoc]
      have hy0 := sc 0 _ h0; have hy1 := sc 1 _ h1; have hy2 := sc 2 _ h2; have hy3 := sc 3 _ h3
      have hl2 := qEq_trans (qEq_sub (qEq_trans (qEq_add hy3 (qEq_mul h8 h7)) qAdd_same_den)
                                     (qEq_trans (qEq_add hy2 (qEq_mul h8 h6)) qAdd_same_den)) qSub_same_den
      have hl1 := qEq_trans (qEq_sub (qEq_trans (qEq_add hy1 (qEq_mul h8 h5)) qAdd_same_den)
                                     (qEq_trans (qEq_add hy0 (qEq_mul h8 h4)) qAdd_same_den)) qSub_same_den
      have hlhs := qEq_trans (qEq_sub hl2 hl1) qSub_same_den
      have hr_y := qEq_trans (qEq_sub (qEq_trans (qEq_sub hy3 hy2) qSub_same_den)
                                      (qEq_trans (qEq_sub hy1 hy0) qSub_same_den)) qSub_same_den
      have hr_v := qEq_trans (qEq_sub (qEq_trans (qEq_sub h7 h6) qSub_same_den)
                                      (qEq_trans (qEq_sub h5 h4) qSub_same_den)) qSub_same_den
      have hrhs := qEq_trans (qEq_add hr_y (qEq_mul h8 hr_v)) qAdd_same_den
      refine qEq_trans hlhs (qEq_trans ?_ (qEq_symm hrhs))
      rw [qEq_same_den]; simp only [Int.mul_sub]; omega

/-- Negation linearity of `chRow`. -/
theorem chRow_neg (ord : List (Nat × Nat)) (v : Nat → Q) (r : Nat) :
    qEq (chRow ord (fun i => qNeg (v i)) r) (qNeg (chRow ord v r)) := by
  have h := chRow_add_mul ord (fun _ => qZero) v (qOfInt (-1)) r
  -- Direct common-den proof on `r`:
  cases r with
  | zero =>
      unfold chRow
      let a := (ord.getD 0 (0, 0)).1; let b := (ord.getD 0 (0, 0)).2
      obtain ⟨M, hM, z, hz⟩ := exists_common_den 2 (fun k => if k = 0 then v a else v b)
      have h0 := hz 0 (by omega); simp only [↓reduceIte] at h0
      have h1 := hz 1 (by omega); simp only [Nat.one_ne_zero, ↓reduceIte] at h1
      have hn0 : qEq (qNeg (v a)) ⟨-z 0, M, hM⟩ := by refine qEq_trans (qEq_neg h0) ?_; unfold qEq qNeg; simp
      have hn1 : qEq (qNeg (v b)) ⟨-z 1, M, hM⟩ := by refine qEq_trans (qEq_neg h1) ?_; unfold qEq qNeg; simp
      have hl := qEq_trans (qEq_sub hn1 hn0) qSub_same_den
      have hr : qEq (qNeg (qSub (v b) (v a))) ⟨-(z 1 - z 0), M, hM⟩ := by
        refine qEq_trans (qEq_neg (qEq_trans (qEq_sub h1 h0) qSub_same_den)) ?_; unfold qEq qNeg; simp
      refine qEq_trans hl (qEq_trans ?_ (qEq_symm hr)); rw [qEq_same_den]; omega
  | succ r' =>
      unfold chRow
      let a1 := (ord.getD r' (0, 0)).1; let b1 := (ord.getD r' (0, 0)).2
      let a2 := (ord.getD (r' + 1) (0, 0)).1; let b2 := (ord.getD (r' + 1) (0, 0)).2
      obtain ⟨M, hM, z, hz⟩ := exists_common_den 4 (fun k => match k with | 0 => v a1 | 1 => v b1 | 2 => v a2 | _ => v b2)
      have h0 := hz 0 (by omega); simp only at h0
      have h1 := hz 1 (by omega); simp only at h1
      have h2 := hz 2 (by omega); simp only at h2
      have h3 := hz 3 (by omega); simp only at h3
      have mkN : ∀ idx qv, qEq qv ⟨z idx, M, hM⟩ → qEq (qNeg qv) ⟨-z idx, M, hM⟩ := by
        intro idx qv hq; refine qEq_trans (qEq_neg hq) ?_; unfold qEq qNeg; simp
      have hl := qEq_trans (qEq_sub (qEq_trans (qEq_sub (mkN 3 _ h3) (mkN 2 _ h2)) qSub_same_den)
                                    (qEq_trans (qEq_sub (mkN 1 _ h1) (mkN 0 _ h0)) qSub_same_den)) qSub_same_den
      have hr : qEq (qNeg (qSub (qSub (v b2) (v a2)) (qSub (v b1) (v a1)))) ⟨-((z 3 - z 2) - (z 1 - z 0)), M, hM⟩ := by
        refine qEq_trans (qEq_neg (qEq_trans (qEq_sub (qEq_trans (qEq_sub h3 h2) qSub_same_den)
                                                      (qEq_trans (qEq_sub h1 h0) qSub_same_den)) qSub_same_den)) ?_
        unfold qEq qNeg; simp
      refine qEq_trans hl (qEq_trans ?_ (qEq_symm hr)); rw [qEq_same_den]; omega

/-- Difference linearity of `chRow`: `chRow ord (y1 - y2) r = chRow ord y1 r - chRow ord y2 r`. -/
theorem chRow_sub (ord : List (Nat × Nat)) (y1 y2 : Nat → Q) (r : Nat) :
    qEq (chRow ord (fun i => qSub (y1 i) (y2 i)) r)
        (qSub (chRow ord y1 r) (chRow ord y2 r)) := by
  have h1 := chRow_add_mul ord y1 y2 (qOfInt (-1)) r
  have h_sub : ∀ a b : Q, qEq (qSub a b) (qAdd a (qMul (qOfInt (-1)) b)) := by
    intro a b; unfold qEq qSub qAdd qMul qOfInt; simp only [Nat.one_mul, Int.natCast_mul]
    have e : a.num * (b.den : Int) + -1 * b.num * (a.den : Int) = a.num * (b.den : Int) - b.num * (a.den : Int) := by
      have : (-1 : Int) * b.num = -b.num := by omega
      rw [this, Int.neg_mul]; omega
    rw [e]
  -- Direct proof via `chRow` congruence:
  have h_congr : ∀ f g : Nat → Q, (∀ i, qEq (f i) (g i)) → qEq (chRow ord f r) (chRow ord g r) := by
    intro f g hfg; cases r with
    | zero => unfold chRow; exact qEq_sub (hfg _) (hfg _)
    | succ r' => unfold chRow; exact qEq_sub (qEq_sub (hfg _) (hfg _)) (qEq_sub (hfg _) (hfg _))
  exact qEq_trans (h_congr _ _ (fun i => h_sub (y1 i) (y2 i))) (qEq_trans h1 (qEq_symm (h_sub _ _)))

/-- All Boolean masks of length `m` (finite list of `2^m` tight-row subsets). -/
def allMasks : Nat → List (List Bool)
  | 0 => [[]]
  | m + 1 => (allMasks m).map (false :: ·) ++ (allMasks m).map (true :: ·)

theorem mem_allMasks {m : Nat} {S : List Bool} (hS : S.length = m) : S ∈ allMasks m := by
  induction m generalizing S with
  | zero => cases S with | nil => simp [allMasks] | cons _ _ => simp at hS
  | succ k ih =>
      cases S with
      | nil => simp at hS
      | cons b rest =>
          have hmem := ih (by simp at hS; omega)
          simp only [allMasks, List.mem_append, List.mem_map]
          cases b
          · exact Or.inl ⟨rest, hmem, rfl⟩
          · exact Or.inr ⟨rest, hmem, rfl⟩

/-- Count of `false` entries in a Boolean mask. -/
def countFalse : List Bool → Nat
  | [] => 0
  | false :: xs => 1 + countFalse xs
  | true :: xs => countFalse xs

theorem countFalse_set_true : ∀ (S : List Bool) (r : Nat),
    r < S.length → S.getD r false = false → countFalse (S.set r true) + 1 = countFalse S
  | [], _, hr, _ => by simp at hr
  | b :: xs, 0, _, hget => by
      simp only [List.getD, List.getElem?_cons_zero, Option.getD_some] at hget
      subst hget; simp [List.set, countFalse]; omega
  | b :: xs, r + 1, hr, hget => by
      have ih := countFalse_set_true xs r (by simp at hr; omega) (by simpa [List.getD] using hget)
      cases b <;> simp [List.set, countFalse] <;> omega

theorem getD_set_eq {α : Type} (d0 : α) : ∀ (L : List α) (r : Nat) (x : α),
    r < L.length → (L.set r x).getD r d0 = x
  | [], _, _, hr => by simp at hr
  | _ :: xs, 0, x, _ => by simp [List.set, List.getD]
  | y :: xs, r + 1, x, hr => by simpa [List.set, List.getD] using getD_set_eq d0 xs r x (by simp at hr; omega)

theorem getD_set_ne {α : Type} (d0 : α) : ∀ (L : List α) (r i : Nat) (x : α),
    i ≠ r → (L.set r x).getD i d0 = L.getD i d0
  | [], _, _, _, _ => by simp [List.set, List.getD]
  | _ :: xs, 0, 0, _, hne => (hne rfl).elim
  | _ :: xs, 0, i + 1, _, _ => by simp [List.set, List.getD]
  | _ :: xs, r + 1, 0, _, _ => by simp [List.set, List.getD]
  | _ :: xs, r + 1, i + 1, x, hne => by simpa [List.set, List.getD] using getD_set_ne d0 xs r i x (by omega)

/-- Notik Lemma 1 (Chamber LP Vertex Attainment, kernel-verified in pure `Init`):
    For every `n ≥ 2` and every valid real 1-separated Golomb ruler `G`, the chamber `InChamber n G`
    attains its exact rational minimum length `y (n - 1)` at some feasible point `y ∈ InChamber n G`. -/
theorem exists_chamber_min {n : Nat} {G : Nat → Q} (hn : 2 ≤ n) (hG : IsRuler n G) :
    ∃ y : Nat → Q, InChamber n G y ∧ ∀ w, InChamber n G w → qLe (y (n - 1)) (w (n - 1)) := by
  obtain ⟨MG, hMG, zG, hzG⟩ := exists_common_den n G
  have ⟨_, hzG1, hzG2⟩ := isRuler_to_int (by omega) hG hzG
  let key : Nat × Nat → Int := fun p => zG p.2 - zG p.1
  let ord : List (Nat × Nat) := sortBy key (pairsUpTo n)
  let M : Nat := ord.length
  have hord_mem : ∀ p, p ∈ ord ↔ p.1 < p.2 ∧ p.2 < n := by
    intro p; simp only [ord, mem_sortBy_iff, mem_pairsUpTo_iff]
  have hord_nodup : ord.Nodup := nodup_sortBy key (pairsUpTo n) (nodup_pairsUpTo n)
  have hord_sorted : IsSortedBy key ord := isSortedBy_sortBy key (pairsUpTo n)
  have hord_bnd : ∀ r, r < M → (ord.getD r (0, 0)).1 < (ord.getD r (0, 0)).2 ∧ (ord.getD r (0, 0)).2 < n := by
    intro r hr
    have hmem : ord.getD r (0, 0) ∈ ord := by
      unfold List.getD; rw [List.getElem?_eq_getElem hr]; simp
    exact (hord_mem _).mp hmem
  have hord_strict : ∀ r, r + 1 < M → key (ord.getD r (0, 0)) < key (ord.getD (r + 1) (0, 0)) := by
    intro r hr
    have hle := isSortedBy_getD_le key (0, 0) ord hord_sorted r hr
    have hb1 := hord_bnd r (by omega)
    have hb2 := hord_bnd (r + 1) hr
    have hne_pair : ord.getD r (0, 0) ≠ ord.getD (r + 1) (0, 0) := by
      intro heq
      have := nodup_getD_inj (0, 0) ord hord_nodup r (r + 1) (by omega) hr heq
      omega
    have hne : (ord.getD r (0, 0)).1 ≠ (ord.getD (r + 1) (0, 0)).1 ∨
               (ord.getD r (0, 0)).2 ≠ (ord.getD (r + 1) (0, 0)).2 := by
      by_cases h1 : (ord.getD r (0, 0)).1 = (ord.getD (r + 1) (0, 0)).1
      · by_cases h2 : (ord.getD r (0, 0)).2 = (ord.getD (r + 1) (0, 0)).2
        · exfalso; apply hne_pair
          cases hA : ord.getD r (0, 0); cases hB : ord.getD (r + 1) (0, 0)
          rw [hA, hB] at h1 h2; simp only at h1 h2; rw [h1, h2]
        · exact Or.inr h2
      · exact Or.inl h1
    have hsep := hzG2 _ _ _ _ hb1.1 hb1.2 hb2.1 hb2.2 hne
    dsimp only [key] at hle ⊢; unfold iabs at hsep; split at hsep <;> omega
  have hord_strict_trans : ∀ r1 r2, r1 < r2 → r2 < M → key (ord.getD r1 (0, 0)) < key (ord.getD r2 (0, 0)) := by
    intro r1 r2 hlt hr2
    induction r2 with
    | zero => omega
    | succ k ih =>
        have hstep := hord_strict k hr2
        by_cases h1 : r1 = k
        · subst h1; exact hstep
        · exact Int.lt_trans (ih (by omega) (by omega)) hstep
  have hord_pos : 0 < M := by
    have h01 : (0, 1) ∈ ord := (hord_mem (0, 1)).mpr ⟨by omega, by omega⟩
    have := List.length_pos_of_mem h01; exact this
  have hord_idx : ∀ i j, i < j → j < n → ∃ r, r < M ∧ ord.getD r (0, 0) = (i, j) := by
    intro i j hij hj
    have hmem : (i, j) ∈ ord := (hord_mem (i, j)).mpr ⟨hij, hj⟩
    obtain ⟨r, hr, hget⟩ := List.mem_iff_getElem.mp hmem
    refine ⟨r, hr, ?_⟩
    unfold List.getD; rw [List.getElem?_eq_getElem hr]; simp [hget]
  -- Equivalence: `InChamber n G y ↔ y 0 = 0 ∧ ∀ r < M, 1 ≤ chRow ord y r`.
  have hch_iff : ∀ y, InChamber n G y ↔ (qEq (y 0) qZero ∧ ∀ r, r < M → qLe qOne (chRow ord y r)) := by
    intro y
    constructor
    · intro hy
      refine ⟨hy.1.1, ?_⟩
      intro r hr
      cases r with
      | zero =>
          unfold chRow
          have hb0 := hord_bnd 0 hr
          exact hy.1.2.1 _ _ hb0.1 hb0.2
      | succ r' =>
          unfold chRow
          have hb1 := hord_bnd r' (by omega)
          have hb2 := hord_bnd (r' + 1) hr
          have hltz := hord_strict r' hr
          have h1 := qEq_trans (qEq_sub (hzG (ord.getD r' (0, 0)).2 hb1.2) (hzG (ord.getD r' (0, 0)).1 (by have := hb1.1; have := hb1.2; omega))) qSub_same_den
          have h2 := qEq_trans (qEq_sub (hzG (ord.getD (r' + 1) (0, 0)).2 hb2.2) (hzG (ord.getD (r' + 1) (0, 0)).1 (by have := hb2.1; have := hb2.2; omega))) qSub_same_den
          have hltG := qEq_congr_qLt (qEq_symm h1) (qEq_symm h2) (qLt_same_den.mpr hltz)
          exact hy.2 _ _ _ _ hb1.1 hb1.2 hb2.1 hb2.2 hltG
    · rintro ⟨hy0, hrows⟩
      obtain ⟨My, hMy, zy, hzy⟩ := exists_common_den n y
      have hzy0 : zy 0 = 0 := by
        have := qEq_trans (qEq_symm (hzy 0 (by omega))) hy0
        unfold qEq qZero at this; simp only [Int.zero_mul, Int.natCast_one, Int.mul_one] at this; exact this
      have hrow_z0 : (My : Int) ≤ zy (ord.getD 0 (0, 0)).2 - zy (ord.getD 0 (0, 0)).1 := by
        have hb0 := hord_bnd 0 hord_pos
        have h1 := qEq_trans (qEq_sub (hzy (ord.getD 0 (0, 0)).2 hb0.2) (hzy (ord.getD 0 (0, 0)).1 (by have := hb0.1; have := hb0.2; omega))) qSub_same_den
        exact qLe_same_den.mp (qEq_congr_qLe (qOne_same_den hMy) (by unfold chRow; exact h1) (hrows 0 hord_pos))
      have hstep_z : ∀ r, r + 1 < M →
          (My : Int) ≤ (zy (ord.getD (r + 1) (0, 0)).2 - zy (ord.getD (r + 1) (0, 0)).1) -
                       (zy (ord.getD r (0, 0)).2 - zy (ord.getD r (0, 0)).1) := by
        intro r hr
        have hb1 := hord_bnd r (by omega)
        have hb2 := hord_bnd (r + 1) hr
        have h1 := qEq_trans (qEq_sub (hzy (ord.getD r (0, 0)).2 hb1.2) (hzy (ord.getD r (0, 0)).1 (by have := hb1.1; have := hb1.2; omega))) qSub_same_den
        have h2 := qEq_trans (qEq_sub (hzy (ord.getD (r + 1) (0, 0)).2 hb2.2) (hzy (ord.getD (r + 1) (0, 0)).1 (by have := hb2.1; have := hb2.2; omega))) qSub_same_den
        have hs := qEq_trans (qEq_sub h2 h1) qSub_same_den
        exact qLe_same_den.mp (qEq_congr_qLe (qOne_same_den hMy) (by unfold chRow; exact hs) (hrows (r + 1) hr))
      have htele := telescope_order (order := ord) (z := zy) (D := (My : Int)) (by omega) hstep_z
      have hy_ruler : IsRuler n y := by
        refine isRuler_of_common_den (by omega) hzy hzy0 ?_ ?_
        · intro i j hij hj
          obtain ⟨r, hr, hreq⟩ := hord_idx i j hij hj
          by_cases hr0 : r = 0
          · subst hr0; rw [hreq] at hrow_z0; dsimp only at hrow_z0; exact hrow_z0
          · have ht := htele 0 r (by omega) hr; rw [hreq] at ht; dsimp only at ht; omega
        · intro i j u v hij hj huv hv hne
          obtain ⟨r1, hr1, h1eq⟩ := hord_idx i j hij hj
          obtain ⟨r2, hr2, h2eq⟩ := hord_idx u v huv hv
          have hrne : r1 ≠ r2 := by
            intro heq; subst heq; rw [h1eq] at h2eq; cases h2eq
            exact hne.elim (fun h => h rfl) (fun h => h rfl)
          by_cases hlt : r1 < r2
          · have ht := htele r1 r2 hlt hr2; rw [h1eq, h2eq] at ht; dsimp only at ht; unfold iabs; split <;> omega
          · have ht := htele r2 r1 (by omega) hr1; rw [h1eq, h2eq] at ht; dsimp only at ht; unfold iabs; split <;> omega
      refine ⟨hy_ruler, ?_⟩
      intro i j u v hij hj huv hv hltG
      obtain ⟨r1, hr1, h1eq⟩ := hord_idx i j hij hj
      obtain ⟨r2, hr2, h2eq⟩ := hord_idx u v huv hv
      have hlt_key : key (ord.getD r1 (0, 0)) < key (ord.getD r2 (0, 0)) := by
        rw [h1eq, h2eq]; dsimp only [key]
        have h1 := qEq_trans (qEq_sub (hzG j hj) (hzG i (by omega))) qSub_same_den
        have h2 := qEq_trans (qEq_sub (hzG v hv) (hzG u (by omega))) qSub_same_den
        exact qLt_same_den.mp (qEq_congr_qLt h1 h2 hltG)
      have hr12 : r1 < r2 := by
        by_cases hlt : r1 < r2
        · exact hlt
        · by_cases heq : r1 = r2
          · subst heq; omega
          · have := hord_strict_trans r2 r1 (by omega) hr1; omega
      have ht := htele r1 r2 hr12 hr2; rw [h1eq, h2eq] at ht; dsimp only at ht
      have h1 := qEq_trans (qEq_sub (hzy j hj) (hzy i (by omega))) qSub_same_den
      have h2 := qEq_trans (qEq_sub (hzy v hv) (hzy u (by omega))) qSub_same_den
      exact qEq_congr_qLe (qEq_symm (qOne_same_den hMy)) (qEq_symm (qEq_trans (qEq_sub h2 h1) qSub_same_den)) (qLe_same_den.mpr (by omega))
  -- Telescoping helper for any perturbation `v`: if `v 0 = 0` and `v j < 0` (`j < n`),
  -- then some row `r < M` has `chRow ord v r < 0`!
  have hneg_row_exists : ∀ (v : Nat → Q), qEq (v 0) qZero → (∃ j, j < n ∧ qLt (v j) qZero) →
      ∃ r, r < M ∧ qLt (chRow ord v r) qZero := by
    intro v hv0 ⟨j, hj, hvj⟩
    have hj_pos : 0 < j := by
      by_cases hj0 : j = 0
      · subst hj0; exfalso
        have := qEq_congr_qLt hv0 (qEq_refl qZero) hvj
        exact qLt_irrefl this
      · omega
    obtain ⟨rj, hrj, hrjeq⟩ := hord_idx 0 j hj_pos hj
    obtain ⟨Mv, hMv, zv, hzv⟩ := exists_common_den n v
    have hzv0 : zv 0 = 0 := by
      have := qEq_trans (qEq_symm (hzv 0 (by omega))) hv0
      unfold qEq qZero at this; simp only [Int.zero_mul, Int.natCast_one, Int.mul_one] at this; exact this
    have hzvj : zv j < 0 := by
      have := qEq_congr_qLt (hzv j hj) (qEq_refl qZero) hvj
      unfold qLt qZero at this; simp only [Int.zero_mul, Int.natCast_one, Int.mul_one] at this; exact this
    -- Prove by induction on `k <= rj`: if every `r <= k` has `0 <= chRow ord v r`, then `0 <= zv(ord[k].2) - zv(ord[k].1)`.
    by_cases hex : ∃ r, r < M ∧ qLt (chRow ord v r) qZero
    · exact hex
    · exfalso
      have hge_all : ∀ k, k < M → 0 ≤ zv (ord.getD k (0, 0)).2 - zv (ord.getD k (0, 0)).1 := by
        intro k
        induction k with
        | zero =>
            intro hk
            have hnotlt : ¬ qLt (chRow ord v 0) qZero := fun h => hex ⟨0, hk, h⟩
            have hb0 := hord_bnd 0 hk
            have h1 := qEq_trans (qEq_sub (hzv (ord.getD 0 (0, 0)).2 hb0.2) (hzv (ord.getD 0 (0, 0)).1 (by have := hb0.1; have := hb0.2; omega))) qSub_same_den
            have hle : qLe qZero (chRow ord v 0) := by
              unfold qLt at hnotlt; unfold qLe; omega
            have hle' := qEq_congr_qLe (qZero_same_den hMv) (by unfold chRow; exact h1) hle
            exact qLe_same_den.mp hle'
        | succ k ih =>
            intro hk
            have hprev := ih (by omega)
            have hnotlt : ¬ qLt (chRow ord v (k + 1)) qZero := fun h => hex ⟨k + 1, hk, h⟩
            have hb1 := hord_bnd k (by omega)
            have hb2 := hord_bnd (k + 1) hk
            have h1 := qEq_trans (qEq_sub (hzv (ord.getD k (0, 0)).2 hb1.2) (hzv (ord.getD k (0, 0)).1 (by have := hb1.1; have := hb1.2; omega))) qSub_same_den
            have h2 := qEq_trans (qEq_sub (hzv (ord.getD (k + 1) (0, 0)).2 hb2.2) (hzv (ord.getD (k + 1) (0, 0)).1 (by have := hb2.1; have := hb2.2; omega))) qSub_same_den
            have hsub := qEq_trans (qEq_sub h2 h1) qSub_same_den
            have hle : qLe qZero (chRow ord v (k + 1)) := by unfold qLt at hnotlt; unfold qLe; omega
            have hdiff : 0 ≤ (zv (ord.getD (k + 1) (0, 0)).2 - zv (ord.getD (k + 1) (0, 0)).1) -
                             (zv (ord.getD k (0, 0)).2 - zv (ord.getD k (0, 0)).1) :=
              qLe_same_den.mp (qEq_congr_qLe (qZero_same_den hMv) (by unfold chRow; exact hsub) hle)
            omega
      have hpos := hge_all rj hrj
      rw [hrjeq] at hpos; dsimp only at hpos; omega
  -- Tight-row masks and full-rank predicate:
  let TightMask : (Nat → Q) → List Bool → Prop := fun y S =>
    S.length = M ∧ ∀ r, r < M → S.getD r false = true → qEq (chRow ord y r) qOne
  let FullRankMask : List Bool → Prop := fun S =>
    ∀ v : Nat → Q, qEq (v 0) qZero →
      (∀ r, r < M → S.getD r false = true → qEq (chRow ord v r) qZero) →
      ∀ i, i < n → qEq (v i) qZero
  -- Step A: Vertex-pushing by induction on `fuel = countFalse S`!
  have hpush : ∀ fuel (y : Nat → Q) (S : List Bool),
      countFalse S = fuel → InChamber n G y → TightMask y S →
      ∃ (yv : Nat → Q) (Sv : List Bool),
        InChamber n G yv ∧ TightMask yv Sv ∧ FullRankMask Sv ∧ qLe (yv (n - 1)) (y (n - 1)) := by
    intro fuel
    induction fuel with
    | zero =>
        intro y S hcf hy hT
        -- Every entry of `S` is `true`, so every row `r < M` is tight!
        -- Any `v` with `chRow ord v r = 0` for all `r < M` has `v i = 0` for all `i < n`.
        have hall_true : ∀ r, r < M → S.getD r false = true := by
          have hlem : ∀ (L : List Bool), countFalse L = 0 → ∀ r, r < L.length → L.getD r false = true := by
            intro L; induction L with
            | nil => intro _ _ hr; simp at hr
            | cons b xs ih =>
                intro hc r hr
                cases b
                · simp [countFalse] at hc
                · cases r with
                  | zero => simp [List.getD]
                  | succ r' => simpa [List.getD] using ih (by simpa [countFalse] using hc) r' (by simp at hr; omega)
          intro r hr; exact hlem S hcf r (by omega)
        refine ⟨y, S, hy, hT, ?_, qLe_refl _⟩
        intro v hv0 hker i hi
        by_cases hnz : ∃ j, j < n ∧ ¬ qEq (v j) qZero
        · exfalso
          obtain ⟨j, hj, hne⟩ := hnz
          -- Either `v j < 0` or `(-v) j < 0`, so some row `r < M` has `chRow ord v r ≠ 0`!
          have hlt_or : qLt (v j) qZero ∨ qLt (qNeg (v j)) qZero := by
            unfold qEq qZero at hne
            unfold qLt qZero qNeg
            simp only [Int.zero_mul, Int.natCast_one, Int.mul_one] at hne ⊢; omega
          rcases hlt_or with hlt | hgt
          · obtain ⟨r, hr, hrow_lt⟩ := hneg_row_exists v hv0 ⟨j, hj, hlt⟩
            have h0 := hker r hr (hall_true r hr)
            exact qLt_irrefl (qEq_congr_qLt h0 (qEq_refl qZero) hrow_lt)
          · have hnv0 : qEq (qNeg (v 0)) qZero := by
              refine qEq_trans (qEq_neg hv0) ?_; unfold qEq qNeg qZero; simp
            obtain ⟨r, hr, hrow_lt⟩ := hneg_row_exists (fun k => qNeg (v k)) hnv0 ⟨j, hj, hgt⟩
            have h0 : qEq (chRow ord (fun k => qNeg (v k)) r) qZero :=
              qEq_trans (chRow_neg ord v r) (qEq_trans (qEq_neg (hker r hr (hall_true r hr))) (by unfold qEq qNeg qZero; simp))
            exact qLt_irrefl (qEq_congr_qLt h0 (qEq_refl qZero) hrow_lt)
        · by_cases heq : qEq (v i) qZero
          · exact heq
          · exfalso; exact hnz ⟨i, hi, heq⟩
    | succ fuel' ih =>
        intro y S hcf hy hT
        by_cases hfull : FullRankMask S
        · exact ⟨y, S, hy, hT, hfull, qLe_refl _⟩
        · -- Not full rank: pick a nonzero kernel vector `v`!
          have hker_ex : ∃ v : Nat → Q, qEq (v 0) qZero ∧
              (∀ r, r < M → S.getD r false = true → qEq (chRow ord v r) qZero) ∧
              (∃ i, i < n ∧ ¬ qEq (v i) qZero) := by
            by_cases hex : ∃ v : Nat → Q, qEq (v 0) qZero ∧
                (∀ r, r < M → S.getD r false = true → qEq (chRow ord v r) qZero) ∧
                (∃ i, i < n ∧ ¬ qEq (v i) qZero)
            · exact hex
            · exfalso; apply hfull
              intro v hv0 hkr i hi
              by_cases hq : qEq (v i) qZero
              · exact hq
              · exfalso; exact hex ⟨v, hv0, hkr, ⟨i, hi, hq⟩⟩
          obtain ⟨v0, hv0_0, hv0_ker, ⟨i0, hi0, hv0_nz⟩⟩ := hker_ex
          -- Orient `v` (`v0` or `-v0`) so `v (n - 1) ≤ 0` and `∃ j < n, v j < 0`!
          have hv_orient : ∃ v : Nat → Q, qEq (v 0) qZero ∧
              (∀ r, r < M → S.getD r false = true → qEq (chRow ord v r) qZero) ∧
              qLe (v (n - 1)) qZero ∧ (∃ j, j < n ∧ qLt (v j) qZero) := by
            have hneg_ok : ∀ w : Nat → Q, qEq (w 0) qZero →
                (∀ r, r < M → S.getD r false = true → qEq (chRow ord w r) qZero) →
                qEq (qNeg (w 0)) qZero ∧ (∀ r, r < M → S.getD r false = true → qEq (chRow ord (fun k => qNeg (w k)) r) qZero) := by
              intro w hw0 hwker
              refine ⟨qEq_trans (qEq_neg hw0) (by unfold qEq qNeg qZero; simp), ?_⟩
              intro r hr hSr
              exact qEq_trans (chRow_neg ord w r) (qEq_trans (qEq_neg (hwker r hr hSr)) (by unfold qEq qNeg qZero; simp))
            by_cases hpos : qLt qZero (v0 (n - 1))
            · have ⟨hn0, hnker⟩ := hneg_ok v0 hv0_0 hv0_ker
              have hlt : qLt (qNeg (v0 (n - 1))) qZero := by
                unfold qLt qZero at hpos; unfold qLt qZero qNeg
                simp only [Int.zero_mul, Int.natCast_one, Int.mul_one] at hpos ⊢; omega
              exact ⟨fun k => qNeg (v0 k), hn0, hnker, by dsimp only; unfold qLt at hlt; unfold qLe; omega, ⟨n - 1, by omega, hlt⟩⟩
            · by_cases hlt : qLt (v0 (n - 1)) qZero
              · exact ⟨v0, hv0_0, hv0_ker, by unfold qLt at hlt; unfold qLe; omega, ⟨n - 1, by omega, hlt⟩⟩
              · have heq0 : qEq (v0 (n - 1)) qZero := by unfold qLt at hpos hlt; unfold qEq; omega
                by_cases hi_lt : qLt (v0 i0) qZero
                · exact ⟨v0, hv0_0, hv0_ker, by unfold qEq at heq0; unfold qLe; omega, ⟨i0, hi0, hi_lt⟩⟩
                · have ⟨hn0, hnker⟩ := hneg_ok v0 hv0_0 hv0_ker
                  have hi_gt : qLt (qNeg (v0 i0)) qZero := by
                    unfold qEq qZero at hv0_nz; unfold qLt qZero at hi_lt; unfold qLt qZero qNeg
                    simp only [Int.zero_mul, Int.natCast_one, Int.mul_one] at hv0_nz hi_lt ⊢; omega
                  exact ⟨fun k => qNeg (v0 k), hn0, hnker, by unfold qEq qZero at heq0; unfold qLe qNeg qZero; simp only [Int.zero_mul, Int.natCast_one, Int.mul_one] at heq0 ⊢; omega, ⟨i0, hi0, hi_gt⟩⟩
          obtain ⟨v, hv0, hvker, hv_last, hv_neg⟩ := hv_orient
          have hneg_ex := hneg_row_exists v hv0 hv_neg
          -- Find `rStar < M` with `chRow ord v rStar < 0` minimizing `(chRow ord y r - 1) / (-chRow ord v r)`!
          have hmin_step : ∀ k, k ≤ M → (∃ r, r < k ∧ qLt (chRow ord v r) qZero) →
              ∃ rStar, rStar < k ∧ ∃ hlt : qLt qZero (qNeg (chRow ord v rStar)),
                ∀ r, r < k → ∀ hr_lt : qLt qZero (qNeg (chRow ord v r)),
                  qLe (qDivPos (qSub (chRow ord y rStar) qOne) (qNeg (chRow ord v rStar)) hlt)
                      (qDivPos (qSub (chRow ord y r) qOne) (qNeg (chRow ord v r)) hr_lt) := by
            intro k
            induction k with
            | zero => intro _ ⟨r, hr, _⟩; omega
            | succ k' ihk =>
                intro hk hex
                have hneg_iff : ∀ q : Q, qLt q qZero ↔ qLt qZero (qNeg q) := by
                  intro q; unfold qLt qZero qNeg; simp only [Int.zero_mul, Int.natCast_one, Int.mul_one]; omega
                by_cases hex_prev : ∃ r, r < k' ∧ qLt (chRow ord v r) qZero
                · obtain ⟨r1, hr1, hlt1, hmin1⟩ := ihk (by omega) hex_prev
                  by_cases hk_lt : qLt (chRow ord v k') qZero
                  · have hlt2 : qLt qZero (qNeg (chRow ord v k')) := (hneg_iff _).mp hk_lt
                    let t1 := qDivPos (qSub (chRow ord y r1) qOne) (qNeg (chRow ord v r1)) hlt1
                    let t2 := qDivPos (qSub (chRow ord y k') qOne) (qNeg (chRow ord v k')) hlt2
                    by_cases h12 : qLe t1 t2
                    · refine ⟨r1, by omega, hlt1, ?_⟩
                      intro r hr hr_lt
                      by_cases hrl : r < k'
                      · exact hmin1 r hrl hr_lt
                      · have : r = k' := by omega
                        subst this; exact h12
                    · refine ⟨k', by omega, hlt2, ?_⟩
                      have h21 : qLe t2 t1 := by unfold qLe at h12 ⊢; omega
                      intro r hr hr_lt
                      by_cases hrl : r < k'
                      · exact qLe_trans h21 (hmin1 r hrl hr_lt)
                      · have : r = k' := by omega
                        subst this; exact qLe_refl _
                  · refine ⟨r1, by omega, hlt1, ?_⟩
                    intro r hr hr_lt
                    by_cases hrl : r < k'
                    · exact hmin1 r hrl hr_lt
                    · have : r = k' := by omega
                      subst this; exact (hk_lt ((hneg_iff _).mpr hr_lt)).elim
                · obtain ⟨r0, hr0, hr0_lt⟩ := hex
                  have hr0_eq : r0 = k' := by
                    by_cases hlt : r0 < k'
                    · exfalso; exact hex_prev ⟨r0, hlt, hr0_lt⟩
                    · omega
                  subst hr0_eq
                  have hlt2 : qLt qZero (qNeg (chRow ord v r0)) := (hneg_iff _).mp hr0_lt
                  refine ⟨r0, by omega, hlt2, ?_⟩
                  intro r hr hr_lt
                  by_cases hrl : r < r0
                  · exfalso; exact hex_prev ⟨r, hrl, (hneg_iff _).mpr hr_lt⟩
                  · have : r = r0 := by omega
                    subst this; exact qLe_refl _
          obtain ⟨rStar, hrStar, hltStar, hminStar⟩ := hmin_step M (Nat.le_refl M) hneg_ex
          let tStar : Q := qDivPos (qSub (chRow ord y rStar) qOne) (qNeg (chRow ord v rStar)) hltStar
          have ⟨hy0_eq, hy_rows⟩ := (hch_iff y).mp hy
          have htStar_nn : qLe qZero tStar := by
            refine qDivPos_nonneg ?_ hltStar
            have hge := hy_rows rStar hrStar
            unfold qLe qOne at hge; unfold qLe qZero qSub qOne
            simp only [Int.zero_mul, Int.natCast_one, Int.mul_one, Int.one_mul] at hge ⊢; omega
          let y' : Nat → Q := fun i => qAdd (y i) (qMul tStar (v i))
          -- Verify `y' ∈ InChamber n G`:
          have hy'_in : InChamber n G y' := by
            refine (hch_iff y').mpr ⟨?_, ?_⟩
            · refine qEq_trans (qEq_add hy0_eq (qEq_mul (qEq_refl tStar) hv0)) ?_
              unfold qEq qAdd qMul qZero; simp
            · intro r hr
              have hlin := chRow_add_mul ord y v tStar r
              refine qEq_congr_qLe (qEq_refl qOne) (qEq_symm hlin) ?_
              by_cases hneg_r : qLt qZero (qNeg (chRow ord v r))
              · have hle_t : qLe tStar (qDivPos (qSub (chRow ord y r) qOne) (qNeg (chRow ord v r)) hneg_r) :=
                  hminStar r hr hneg_r
                have hmul_le := (qLe_qDivPos_iff hneg_r).mp hle_t
                -- `tStar * (-chRow v r) ≤ chRow y r - 1` implies `1 ≤ chRow y r + tStar * chRow v r`!
                obtain ⟨MT, hMT, zT, hzT⟩ := exists_common_den 3 (fun k => match k with | 0 => chRow ord y r | 1 => chRow ord v r | _ => tStar)
                have h0 := hzT 0 (by omega); simp only at h0
                have h1 := hzT 1 (by omega); simp only at h1
                have h2 := hzT 2 (by omega); simp only at h2
                have hMT2 : 0 < MT * MT := Nat.mul_pos hMT hMT
                have h0s : qEq (chRow ord y r) ⟨zT 0 * (MT : Int), MT * MT, hMT2⟩ := by
                  refine qEq_trans h0 ?_; unfold qEq; simp only [Int.natCast_mul]; rw [Int.mul_assoc]
                have h1n : qEq (qNeg (chRow ord v r)) ⟨-zT 1, MT, hMT⟩ := by
                  refine qEq_trans (qEq_neg h1) ?_; unfold qEq qNeg; simp
                have hlhs_m : qEq (qMul tStar (qNeg (chRow ord v r))) ⟨zT 2 * (-zT 1), MT * MT, hMT2⟩ := qEq_mul h2 h1n
                have hrhs_m : qEq (qSub (chRow ord y r) qOne) ⟨zT 0 * (MT : Int) - ((MT * MT : Nat) : Int), MT * MT, hMT2⟩ :=
                  qEq_trans (qEq_sub h0s (qOne_same_den hMT2)) qSub_same_den
                have hint_m : zT 2 * (-zT 1) ≤ zT 0 * (MT : Int) - ((MT * MT : Nat) : Int) :=
                  qLe_same_den.mp (qEq_congr_qLe hlhs_m hrhs_m hmul_le)
                have hsum : qEq (qAdd (chRow ord y r) (qMul tStar (chRow ord v r)))
                                ⟨zT 0 * (MT : Int) + zT 2 * zT 1, MT * MT, hMT2⟩ :=
                  qEq_trans (qEq_add h0s (qEq_mul h2 h1)) qAdd_same_den
                refine qEq_congr_qLe (qEq_symm (qOne_same_den hMT2)) (qEq_symm hsum) (qLe_same_den.mpr ?_)
                rw [Int.mul_neg] at hint_m; omega
              · -- `0 ≤ chRow ord v r` and `0 ≤ tStar`, so `1 ≤ chRow y r ≤ chRow y r + tStar * chRow v r`!
                have hvr_nn : qLe qZero (chRow ord v r) := by
                  unfold qLt qZero qNeg at hneg_r; unfold qLe qZero
                  simp only [Int.zero_mul, Int.natCast_one, Int.mul_one] at hneg_r ⊢; omega
                have hprod_nn : qLe qZero (qMul tStar (chRow ord v r)) := by
                  have ht0 : 0 ≤ tStar.num := by unfold qLe qZero at htStar_nn; simp only [Int.zero_mul, Int.natCast_one, Int.mul_one] at htStar_nn; omega
                  have hv0' : 0 ≤ (chRow ord v r).num := by unfold qLe qZero at hvr_nn; simp only [Int.zero_mul, Int.natCast_one, Int.mul_one] at hvr_nn; omega
                  unfold qLe qZero qMul; simp only [Int.zero_mul, Int.natCast_one, Int.mul_one]
                  exact Int.mul_nonneg ht0 hv0'
                have hadd_ge : qLe (chRow ord y r) (qAdd (chRow ord y r) (qMul tStar (chRow ord v r))) := by
                  have hp0 : 0 ≤ (qMul tStar (chRow ord v r)).num := by
                    unfold qLe qZero at hprod_nn; simp only [Int.zero_mul, Int.natCast_one, Int.mul_one] at hprod_nn; omega
                  unfold qLe qAdd; simp only [Int.natCast_mul]
                  rw [Int.add_mul]
                  have h1 : (chRow ord y r).num * ((chRow ord y r).den * (qMul tStar (chRow ord v r)).den : Int) =
                            (chRow ord y r).num * ((qMul tStar (chRow ord v r)).den : Int) * ((chRow ord y r).den : Int) := by
                    simp only [Int.mul_assoc]; rw [Int.mul_comm ((chRow ord y r).den : Int)]
                  have h2 : 0 ≤ (qMul tStar (chRow ord v r)).num * ((chRow ord y r).den : Int) * ((chRow ord y r).den : Int) :=
                    Int.mul_nonneg (Int.mul_nonneg hp0 (by have := q_den_int_pos (chRow ord y r); omega))
                                   (by have := q_den_int_pos (chRow ord y r); omega)
                  omega
                exact qLe_trans (hy_rows r hr) hadd_ge
          -- Verify `y' (n - 1) ≤ y (n - 1)`:
          have hy'_le : qLe (y' (n - 1)) (y (n - 1)) := by
            have ht0 : 0 ≤ tStar.num := by unfold qLe qZero at htStar_nn; simp only [Int.zero_mul, Int.natCast_one, Int.mul_one] at htStar_nn; omega
            have hv0' : (v (n - 1)).num ≤ 0 := by unfold qLe qZero at hv_last; simp only [Int.zero_mul, Int.natCast_one, Int.mul_one] at hv_last; omega
            have hprod_le : tStar.num * (v (n - 1)).num ≤ 0 := by
              have := Int.mul_nonneg ht0 (by omega : 0 ≤ -(v (n - 1)).num)
              rw [Int.mul_neg] at this; omega
            dsimp only [y']; unfold qLe qAdd qMul; simp only [Int.natCast_mul]
            rw [Int.add_mul]
            have h1 : (y (n - 1)).num * (((tStar.den : Int) * ((v (n - 1)).den : Int)) * ((y (n - 1)).den : Int)) =
                      (y (n - 1)).num * ((y (n - 1)).den : Int) * ((tStar.den : Int) * ((v (n - 1)).den : Int)) := by
              simp only [Int.mul_assoc]
              rw [Int.mul_comm ((v (n - 1)).den : Int) ((y (n - 1)).den : Int),
                  Int.mul_left_comm (tStar.den : Int) ((y (n - 1)).den : Int)]
            have h2 : (tStar.num * (v (n - 1)).num) * ((y (n - 1)).den : Int) * ((y (n - 1)).den : Int) ≤ 0 := by
              have hnn : 0 ≤ ((y (n - 1)).den : Int) * ((y (n - 1)).den : Int) :=
                Int.mul_nonneg (by have := q_den_int_pos (y (n - 1)); omega) (by have := q_den_int_pos (y (n - 1)); omega)
              have := Int.mul_nonneg (by omega : 0 ≤ -(tStar.num * (v (n - 1)).num)) hnn
              rw [Int.neg_mul] at this
              have e : (tStar.num * (v (n - 1)).num) * ((y (n - 1)).den : Int) * ((y (n - 1)).den : Int) =
                       (tStar.num * (v (n - 1)).num) * (((y (n - 1)).den : Int) * ((y (n - 1)).den : Int)) := Int.mul_assoc _ _ _
              omega
            have e0 : (y (n - 1)).num * ((tStar.den : Int) * ((v (n - 1)).den : Int)) * ((y (n - 1)).den : Int) =
                      (y (n - 1)).num * (((tStar.den : Int) * ((v (n - 1)).den : Int)) * ((y (n - 1)).den : Int)) := Int.mul_assoc _ _ _
            have e1 : (y (n - 1)).num * (((y (n - 1)).den : Int) * ((tStar.den : Int) * ((v (n - 1)).den : Int))) =
                      (y (n - 1)).num * ((y (n - 1)).den : Int) * ((tStar.den : Int) * ((v (n - 1)).den : Int)) := (Int.mul_assoc _ _ _).symm
            omega
          -- Verify `rStar` was previously `false` in `S`, and is NOW tight in `y'`!
          have hrStar_false : S.getD rStar false = false := by
            cases hval : S.getD rStar false
            · rfl
            · exfalso
              have h0 := hvker rStar hrStar hval
              have hneg0 : qEq (qNeg (chRow ord v rStar)) qZero :=
                qEq_trans (qEq_neg h0) (by unfold qEq qNeg qZero; simp)
              exact qLt_irrefl (qEq_congr_qLt (qEq_refl qZero) hneg0 hltStar)
          have hrStar_tight : qEq (chRow ord y' rStar) qOne := by
            have hlin := chRow_add_mul ord y v tStar rStar
            have hcan := qDivPos_mul_cancel (a := qSub (chRow ord y rStar) qOne) hltStar
            refine qEq_trans hlin ?_
            obtain ⟨MT, hMT, zT, hzT⟩ := exists_common_den 3 (fun k => match k with | 0 => chRow ord y rStar | 1 => chRow ord v rStar | _ => tStar)
            have h0 := hzT 0 (by omega); simp only at h0
            have h1 := hzT 1 (by omega); simp only at h1
            have h2 := hzT 2 (by omega); simp only at h2
            have hMT2 : 0 < MT * MT := Nat.mul_pos hMT hMT
            have h0s : qEq (chRow ord y rStar) ⟨zT 0 * (MT : Int), MT * MT, hMT2⟩ := by
              refine qEq_trans h0 ?_; unfold qEq; simp only [Int.natCast_mul]; rw [Int.mul_assoc]
            have h1n : qEq (qNeg (chRow ord v rStar)) ⟨-zT 1, MT, hMT⟩ := by
              refine qEq_trans (qEq_neg h1) ?_; unfold qEq qNeg; simp
            have heq_m : zT 2 * (-zT 1) = zT 0 * (MT : Int) - ((MT * MT : Nat) : Int) :=
              qEq_same_den.mp (qEq_trans (qEq_symm (qEq_mul h2 h1n))
                (qEq_trans hcan (qEq_trans (qEq_sub h0s (qOne_same_den hMT2)) qSub_same_den)))
            have hsum := qEq_trans (qEq_add h0s (qEq_mul h2 h1)) qAdd_same_den
            refine qEq_trans hsum (qEq_trans ?_ (qEq_symm (qOne_same_den hMT2)))
            rw [qEq_same_den]; simp only; rw [Int.mul_neg] at heq_m; omega
          let S' := S.set rStar true
          have hT' : TightMask y' S' := by
            refine ⟨by simp [S', hT.1], ?_⟩
            intro r hr hSr'
            by_cases hrr : r = rStar
            · subst hrr; exact hrStar_tight
            · rw [getD_set_ne false S rStar r true hrr] at hSr'
              have hlin := chRow_add_mul ord y v tStar r
              have hv0r := hvker r hr hSr'
              have hy1r := hT.2 r hr hSr'
              refine qEq_trans hlin (qEq_trans (qEq_add hy1r (qEq_mul (qEq_refl tStar) hv0r)) ?_)
              unfold qEq qAdd qMul qOne qZero; simp
          have hcf' : countFalse S' = fuel' := by
            have := countFalse_set_true S rStar (by omega) hrStar_false
            dsimp only [S']; omega
          obtain ⟨yv, Sv, hyv_in, hyv_T, hyv_full, hyv_le⟩ := ih y' S' hcf' hy'_in hT'
          exact ⟨yv, Sv, hyv_in, hyv_T, hyv_full, qLe_trans hyv_le hy'_le⟩
  -- Uniqueness of any two solutions sharing a `FullRankMask`:
  have huniq_mask : ∀ S y1 y2, InChamber n G y1 → InChamber n G y2 →
      FullRankMask S → TightMask y1 S → TightMask y2 S → qEq (y1 (n - 1)) (y2 (n - 1)) := by
    intro S y1 y2 hy1 hy2 hfull hT1 hT2
    let v : Nat → Q := fun i => qSub (y1 i) (y2 i)
    have hv0 : qEq (v 0) qZero := by
      refine qEq_trans (qEq_sub hy1.1.1 hy2.1.1) ?_; unfold qEq qSub qZero; simp
    have hvker : ∀ r, r < M → S.getD r false = true → qEq (chRow ord v r) qZero := by
      intro r hr hSr
      refine qEq_trans (chRow_sub ord y1 y2 r) (qEq_trans (qEq_sub (hT1.2 r hr hSr) (hT2.2 r hr hSr)) ?_)
      unfold qEq qSub qOne qZero; simp
    have hlast := hfull v hv0 hvker (n - 1) (by omega)
    unfold v qEq qSub qZero at hlast; unfold qEq
    simp only [Int.zero_mul, Int.natCast_one, Int.mul_one] at hlast; omega
  -- Step B: Finite minimum over any list `L : List (List Bool)` of masks!
  have hmin_masks : ∀ (L : List (List Bool)),
      (∃ S ∈ L, FullRankMask S ∧ ∃ y, InChamber n G y ∧ TightMask y S) →
      ∃ yStar : Nat → Q, InChamber n G yStar ∧
        ∀ S ∈ L, FullRankMask S → ∀ y, InChamber n G y → TightMask y S → qLe (yStar (n - 1)) (y (n - 1)) := by
    intro L
    induction L with
    | nil => intro ⟨_, hmem, _⟩; simp at hmem
    | cons S rest ih =>
        intro hex
        by_cases hS : FullRankMask S ∧ ∃ y, InChamber n G y ∧ TightMask y S
        · obtain ⟨hS_full, yS, hyS_in, hyS_T⟩ := hS
          by_cases hrest : ∃ S' ∈ rest, FullRankMask S' ∧ ∃ y, InChamber n G y ∧ TightMask y S'
          · obtain ⟨yR, hyR_in, hyR_min⟩ := ih hrest
            by_cases hle : qLe (yS (n - 1)) (yR (n - 1))
            · refine ⟨yS, hyS_in, ?_⟩
              intro S0 hmem hfull0 y0 hy0 hT0
              rcases List.mem_cons.mp hmem with rfl | hmemR
              · have heq := huniq_mask S0 yS y0 hyS_in hy0 hS_full hyS_T hT0
                exact qEq_congr_qLe (qEq_refl _) heq (qLe_refl _)
              · exact qLe_trans hle (hyR_min S0 hmemR hfull0 y0 hy0 hT0)
            · refine ⟨yR, hyR_in, ?_⟩
              have hge : qLe (yR (n - 1)) (yS (n - 1)) := by unfold qLe at hle ⊢; omega
              intro S0 hmem hfull0 y0 hy0 hT0
              rcases List.mem_cons.mp hmem with rfl | hmemR
              · have heq := huniq_mask S0 yS y0 hyS_in hy0 hS_full hyS_T hT0
                exact qEq_congr_qLe (qEq_refl _) heq hge
              · exact hyR_min S0 hmemR hfull0 y0 hy0 hT0
          · refine ⟨yS, hyS_in, ?_⟩
            intro S0 hmem hfull0 y0 hy0 hT0
            rcases List.mem_cons.mp hmem with rfl | hmemR
            · have heq := huniq_mask S0 yS y0 hyS_in hy0 hS_full hyS_T hT0
              exact qEq_congr_qLe (qEq_refl _) heq (qLe_refl _)
            · exfalso; exact hrest ⟨S0, hmemR, hfull0, y0, hy0, hT0⟩
        · have hrest : ∃ S' ∈ rest, FullRankMask S' ∧ ∃ y, InChamber n G y ∧ TightMask y S' := by
            obtain ⟨S0, hmem, h0⟩ := hex
            rcases List.mem_cons.mp hmem with rfl | hmemR
            · exact (hS h0).elim
            · exact ⟨S0, hmemR, h0⟩
          obtain ⟨yR, hyR_in, hyR_min⟩ := ih hrest
          refine ⟨yR, hyR_in, ?_⟩
          intro S0 hmem hfull0 y0 hy0 hT0
          rcases List.mem_cons.mp hmem with rfl | hmemR
          · exact (hS ⟨hfull0, y0, hy0, hT0⟩).elim
          · exact hyR_min S0 hmemR hfull0 y0 hy0 hT0
  -- Seed `allMasks M` with the vertex obtained by pushing `G` itself!
  let S0 := List.replicate M false
  have hT0 : TightMask G S0 := by
    refine ⟨by simp [S0], ?_⟩
    intro r hr htrue
    have hget : S0.getD r false = false := by
      unfold S0 List.getD; rw [List.getElem?_eq_getElem (by simp; exact hr)]; simp
    rw [hget] at htrue; cases htrue
  obtain ⟨y0, Sv0, hy0_in, hy0_T, hy0_full, _⟩ := hpush (countFalse S0) G S0 rfl (inChamber_self hG) hT0
  obtain ⟨yStar, hyStar_in, hyStar_min⟩ :=
    hmin_masks (allMasks M) ⟨Sv0, mem_allMasks hy0_T.1, hy0_full, y0, hy0_in, hy0_T⟩
  refine ⟨yStar, hyStar_in, ?_⟩
  intro w hw
  have hTw0 : TightMask w S0 := by
    refine ⟨by simp [S0], ?_⟩
    intro r hr htrue
    have hget : S0.getD r false = false := by
      unfold S0 List.getD; rw [List.getElem?_eq_getElem (by simp; exact hr)]; simp
    rw [hget] at htrue; cases htrue
  obtain ⟨wv, Swv, hwv_in, hwv_T, hwv_full, hwv_le⟩ := hpush (countFalse S0) w S0 rfl hw hTw0
  exact qLe_trans (hyStar_min Swv (mem_allMasks hwv_T.1) hwv_full wv hwv_in hwv_T) hwv_le

/-- Integer Golomb ruler predicate (`Nat`-valued marks). -/
def IsIntGolomb (m : Nat) (S : Nat → Nat) : Prop :=
  S 0 = 0 ∧
  (∀ i j, i < j → j < m → S i < S j) ∧
  (∀ i j u v, i < j → j < m → u < v → v < m → (i ≠ u ∨ j ≠ v) → S j - S i ≠ S v - S u)

/-- Helper: deleting one index `k` from a `Nat` sequence of length `m + 1`. -/
def deleteAt (S : Nat → Nat) (k : Nat) (i : Nat) : Nat :=
  if i < k then S i else S (i + 1)

/-- Pruning Lemma (Theorem 3, Part 1): From any `m`-mark integer Golomb ruler `S` and any
    threshold `K` with `K + 2 ≤ m`, deleting at most `K` marks and shifting to start at `0`
    produces a valid `m'`-mark integer Golomb ruler `T` with `m - K ≤ m'`, `m' ≤ m`,
    all pairwise differences `≥ K + 1`, and length `T (m' - 1) ≤ S (m - 1)`. -/
theorem lemma3_prune_short_diffs :
    ∀ K m (S : Nat → Nat), IsIntGolomb m S → K + 2 ≤ m →
      ∃ m', ∃ T : Nat → Nat, m - K ≤ m' ∧ m' ≤ m ∧ IsIntGolomb m' T ∧
        (∀ i j, i < j → j < m' → K + 1 ≤ T j - T i) ∧
        T (m' - 1) ≤ S (m - 1) := by
  intro K
  induction K with
  | zero =>
      intro m S hS hm
      refine ⟨m, S, by omega, by omega, hS, ?_, by omega⟩
      intro i j hij hj; have := hS.2.1 i j hij hj; omega
  | succ K ih =>
      intro m S hS hm
      obtain ⟨m1, T, hm1_ge, hm1_le, hT, hT_dmin, hT_len⟩ := ih m S hS (by omega)
      -- Either no pair in `T` has difference `K + 1`, or a unique pair `(i0, j0)` does.
      by_cases hex : ∃ i0 j0, i0 < j0 ∧ j0 < m1 ∧ T j0 - T i0 = K + 1
      · obtain ⟨i0, j0, hi0j0, hj0, hdiff0⟩ := hex
        -- Delete mark `j0` (note `0 < j0`, so `deleteAt T j0 0 = T 0 = 0`!).
        let T' := deleteAt T j0
        have hT'_mono : ∀ i j, i < j → j < m1 - 1 → T' i < T' j := by
          intro i j hij hj
          dsimp only [T', deleteAt]
          by_cases hi : i < j0 <;> by_cases hj' : j < j0
          · simp only [hi, hj', ↓reduceIte]; exact hT.2.1 i j hij (by omega)
          · simp only [hi, hj', ↓reduceIte]; exact hT.2.1 i (j + 1) (by omega) (by omega)
          · omega
          · simp only [hi, hj', ↓reduceIte]; exact hT.2.1 (i + 1) (j + 1) (by omega) (by omega)
        have hT'_gol : IsIntGolomb (m1 - 1) T' := by
          refine ⟨?_, hT'_mono, ?_⟩
          · dsimp only [T', deleteAt]
            have h0j : 0 < j0 := by omega
            simp only [h0j, ↓reduceIte]
            exact hT.1
          · intro i j u v hij hj huv hv hne
            let f : Nat → Nat := fun a => if a < j0 then a else a + 1
            have hdel : ∀ k, T' k = T (f k) := fun k => by dsimp only [T', deleteAt, f]; split <;> rfl
            have hf_inj : ∀ a b, f a = f b → a = b := by
              intro a b hab; dsimp only [f] at hab
              by_cases ha : a < j0 <;> by_cases hb : b < j0 <;> simp only [ha, hb, ↓reduceIte] at hab <;> omega
            have hfi : f i < f j := by dsimp only [f]; by_cases ha : i < j0 <;> by_cases hb : j < j0 <;> simp only [ha, hb, ↓reduceIte] <;> omega
            have hfu : f u < f v := by dsimp only [f]; by_cases ha : u < j0 <;> by_cases hb : v < j0 <;> simp only [ha, hb, ↓reduceIte] <;> omega
            have hne' : f i ≠ f u ∨ f j ≠ f v := by
              rcases hne with h1 | h2
              · exact Or.inl (fun h => h1 (hf_inj i u h))
              · exact Or.inr (fun h => h2 (hf_inj j v h))
            rw [hdel j, hdel i, hdel v, hdel u]
            exact hT.2.2 (f i) (f j) (f u) (f v) hfi (by dsimp only [f]; split <;> omega) hfu (by dsimp only [f]; split <;> omega) hne'
        have hT'_dmin : ∀ i j, i < j → j < m1 - 1 → K + 2 ≤ T' j - T' i := by
          intro i j hij hj
          let f : Nat → Nat := fun a => if a < j0 then a else a + 1
          have hdel : ∀ k, T' k = T (f k) := fun k => by dsimp only [T', deleteAt, f]; split <;> rfl
          have hfi : f i < f j := by dsimp only [f]; by_cases ha : i < j0 <;> by_cases hb : j < j0 <;> simp only [ha, hb, ↓reduceIte] <;> omega
          have hfj_lt : f j < m1 := by dsimp only [f]; split <;> omega
          have hfj_ne : f j ≠ j0 := by dsimp only [f]; split <;> omega
          have hge := hT_dmin (f i) (f j) hfi hfj_lt
          have hne := hT.2.2 (f i) (f j) i0 j0 hfi hfj_lt hi0j0 hj0 (Or.inr hfj_ne)
          rw [hdel j, hdel i]; omega
        have hT'_len : T' (m1 - 1 - 1) ≤ S (m - 1) := by
          dsimp only [T', deleteAt]
          by_cases hlt : m1 - 1 - 1 < j0
          · simp only [hlt, ↓reduceIte]
            by_cases heq : m1 - 1 - 1 = m1 - 1
            · omega
            · have := hT.2.1 (m1 - 1 - 1) (m1 - 1) (by omega) (by omega); omega
          · simp only [hlt, ↓reduceIte]
            have heq : m1 - 1 - 1 + 1 = m1 - 1 := by omega
            rw [heq]; exact hT_len
        exact ⟨m1 - 1, T', by omega, by omega, hT'_gol, hT'_dmin, hT'_len⟩
      · refine ⟨m1, T, by omega, hm1_le, hT, ?_, hT_len⟩
        intro i j hij hj
        have hge := hT_dmin i j hij hj
        by_cases heq : T j - T i = K + 1
        · exfalso; exact hex ⟨i, j, hij, hj, heq⟩
        · omega

/-- Convert an integer Golomb ruler `T` into a `Q`-valued real 1-separated ruler `fun i => qOfInt (T i)`. -/
theorem intGolomb_to_isRuler {m : Nat} {T : Nat → Nat} (hm : 2 ≤ m) (hT : IsIntGolomb m T) :
    IsRuler m (fun i => qOfInt (T i)) := by
  refine isRuler_of_common_den (M := 1) (hM := by omega) (z := fun i => (T i : Int)) (by omega)
    (fun i _ => qEq_refl _) (by rw [hT.1]; rfl) ?_ ?_
  · intro i j hij hj; have := hT.2.1 i j hij hj; omega
  · intro i j u v hij hj huv hv hne
    have h1 := hT.2.1 i j hij hj
    have h2 := hT.2.1 u v huv hv
    have hne' := hT.2.2 i j u v hij hj huv hv hne
    unfold iabs; split <;> omega

/-- Theorem 3 (Part 1 — General Pruned-Ruler Decoupling): Gluing a unique chamber optimum `A`
    with `A(nA - 1) ≤ K` onto any `m`-mark integer Golomb ruler `S` (`K + 2 ≤ m`) after pruning
    at most `K` marks produces an `(nA + m')`-mark chamber (`m - K ≤ m' ≤ m`) whose EVERY
    optimal point carries the exact prefix `A` and has length `≤ A(nA - 1) + 2*S(m - 1) + 1`. -/
theorem thm3_pruned_ruler_decoupling {nA m K : Nat} {A : Nat → Q} {S : Nat → Nat}
    (hnA : 2 ≤ nA) (hA : UniqueChamberOpt nA A)
    (hAK : qLe (A (nA - 1)) (qOfInt K))
    (hS : IsIntGolomb m S) (hm : K + 2 ≤ m) :
    ∃ m', ∃ G : Nat → Q, m - K ≤ m' ∧ m' ≤ m ∧ IsRuler (nA + m') G ∧
      (∃ yMin, InChamber (nA + m') G yMin ∧
        ∀ w, InChamber (nA + m') G w → qLe (yMin (nA + m' - 1)) (w (nA + m' - 1))) ∧
      (∀ y, InChamber (nA + m') G y →
        (∀ w, InChamber (nA + m') G w → qLe (y (nA + m' - 1)) (w (nA + m' - 1))) →
        (∀ i, i < nA → qEq (y i) (A i)) ∧
        qLe (y (nA + m' - 1)) (qAdd (A (nA - 1)) (qAdd (qOfInt (2 * (S (m - 1) : Int))) qOne))) := by
  obtain ⟨m', T, hm'_ge, hm'_le, hT, hT_dmin, hT_len⟩ := lemma3_prune_short_diffs K m S hS hm
  let B : Nat → Q := fun i => qOfInt (T i)
  have hB : IsRuler m' B := intGolomb_to_isRuler (by omega) hT
  have hdmin : ∀ i j, i < j → j < m' → qLe (qAdd (A (nA - 1)) qOne) (qSub (B j) (B i)) := by
    intro i j hij hj
    have h1 : qLe (qAdd (A (nA - 1)) qOne) (qAdd (qOfInt K) qOne) := by
      unfold qLe qOfInt at hAK
      unfold qLe qAdd qOne qOfInt
      simp only [Nat.mul_one, Int.natCast_one, Int.mul_one, Int.one_mul, Int.add_mul] at hAK ⊢
      have := q_den_int_pos (A (nA - 1)); omega
    have h2 : qLe (qAdd (qOfInt K) qOne) (qSub (B j) (B i)) := by
      have hd := hT_dmin i j hij hj
      have hlt := hT.2.1 i j hij hj
      dsimp only [B]; unfold qLe qAdd qSub qOne qOfInt; simp; omega
    exact qLe_trans h1 h2
  have ⟨hGr, hdec⟩ := lemma3_universal_block_decoupling hnA (by omega) hA hB hdmin
  refine ⟨m', glueRuler nA A B (B (m' - 1)), hm'_ge, hm'_le, hGr, exists_chamber_min (by omega) hGr, ?_⟩
  intro y hy hopt
  have ⟨hpref, hlen⟩ := hdec y hy hopt
  refine ⟨hpref, qLe_trans hlen ?_⟩
  obtain ⟨MA, hMA, zA, hzA⟩ := exists_common_den 1 (fun _ => A (nA - 1))
  have h0 := hzA 0 (by omega)
  have hl1 : qEq (qAdd (A (nA - 1)) (qAdd (qMul (qOfInt 2) (B (m' - 1))) qOne))
                 ⟨zA 0 + (2 * (T (m' - 1) : Int) + 1) * (MA : Int), MA, hMA⟩ := by
    have hb : qEq (qAdd (qMul (qOfInt 2) (B (m' - 1))) qOne) ⟨(2 * (T (m' - 1) : Int) + 1) * (MA : Int), MA, hMA⟩ := by
      dsimp only [B]; unfold qEq qAdd qMul qOne qOfInt; simp
    exact qEq_trans (qEq_add h0 hb) qAdd_same_den
  have hr1 : qEq (qAdd (A (nA - 1)) (qAdd (qOfInt (2 * (S (m - 1) : Int))) qOne))
                 ⟨zA 0 + (2 * (S (m - 1) : Int) + 1) * (MA : Int), MA, hMA⟩ := by
    have hs : qEq (qAdd (qOfInt (2 * (S (m - 1) : Int))) qOne) ⟨(2 * (S (m - 1) : Int) + 1) * (MA : Int), MA, hMA⟩ := by
      unfold qEq qAdd qOne qOfInt; simp
    exact qEq_trans (qEq_add h0 hs) qAdd_same_den
  refine qEq_congr_qLe (qEq_symm hl1) (qEq_symm hr1) (qLe_same_den.mpr ?_)
  have hm_le := Int.mul_le_mul_of_nonneg_right (by omega : 2 * (T (m' - 1) : Int) + 1 ≤ 2 * (S (m - 1) : Int) + 1) (by omega : (0 : Int) ≤ (MA : Int))
  omega

/-- Elementary odd-prime predicate in `Init` (no Mathlib dependency). -/
def IsOddPrime (p : Nat) : Prop :=
  3 ≤ p ∧ p % 2 = 1 ∧ ∀ a b, 0 < a → a < p → 0 < b → b < p → (a * b) % p ≠ 0

/-- Erdős–Turán quadratic-length integer Golomb ruler `E_p(k) = 2*p*k + (k^2 mod p)` for odd prime `p`. -/
def erdosTuranNat (p k : Nat) : Nat :=
  2 * p * k + (k * k) % p

/-- Helper: `(a * b) % p = ((a % p) * (b % p)) % p` in `Init` (`Nat.mul_mod`). -/
theorem erdosTuran_isIntGolomb {p : Nat} (hp : IsOddPrime p) :
    IsIntGolomb p (erdosTuranNat p) ∧
    (∀ i j, i < j → j < p → p + 1 ≤ erdosTuranNat p j - erdosTuranNat p i) ∧
    erdosTuranNat p (p - 1) = 2 * p * p - 2 * p + 1 := by
  have hp3 : 3 ≤ p := hp.1
  have hmod_lt : ∀ k, (k * k) % p < p := fun k => Nat.mod_lt _ (by omega)
  have hdmin : ∀ i j, i < j → j < p → p + 1 ≤ erdosTuranNat p j - erdosTuranNat p i := by
    intro i j hij hj
    unfold erdosTuranNat
    have hri := hmod_lt i
    have hrj := hmod_lt j
    have hmul : 2 * p * i + 2 * p ≤ 2 * p * j := by
      have : 2 * p * (i + 1) ≤ 2 * p * j := Nat.mul_le_mul_left (2 * p) (by omega)
      rw [Nat.mul_add, Nat.mul_one] at this; exact this
    omega
  have hmono : ∀ i j, i < j → j < p → erdosTuranNat p i < erdosTuranNat p j := by
    intro i j hij hj; have := hdmin i j hij hj; omega
  have hdist : ∀ i j u v, i < j → j < p → u < v → v < p → (i ≠ u ∨ j ≠ v) →
      erdosTuranNat p j - erdosTuranNat p i ≠ erdosTuranNat p v - erdosTuranNat p u := by
    intro i j u v hij hj huv hv hne heq
    have h1 := hmono i j hij hj
    have h2 := hmono u v huv hv
    unfold erdosTuranNat at heq
    have hri := hmod_lt i; have hrj := hmod_lt j
    have hru := hmod_lt u; have hrv := hmod_lt v
    -- Show `j - i = v - u` by bounding the remainder terms inside `(-2p, 2p)`.
    have hdi : j - i = v - u := by
      by_cases hlt : j - i < v - u
      · have hle : 2 * p * (j - i + 1) ≤ 2 * p * (v - u) := Nat.mul_le_mul_left (2 * p) (by omega)
        have e1 : 2 * p * j - 2 * p * i = 2 * p * (j - i) := (Nat.mul_sub_left_distrib (2 * p) j i).symm
        have e2 : 2 * p * v - 2 * p * u = 2 * p * (v - u) := (Nat.mul_sub_left_distrib (2 * p) v u).symm
        rw [Nat.mul_add, Nat.mul_one] at hle
        have : 2 * p * i ≤ 2 * p * j := Nat.mul_le_mul_left (2 * p) (by omega)
        have : 2 * p * u ≤ 2 * p * v := Nat.mul_le_mul_left (2 * p) (by omega)
        omega
      · by_cases hgt : v - u < j - i
        · have hle : 2 * p * (v - u + 1) ≤ 2 * p * (j - i) := Nat.mul_le_mul_left (2 * p) (by omega)
          have e1 : 2 * p * j - 2 * p * i = 2 * p * (j - i) := (Nat.mul_sub_left_distrib (2 * p) j i).symm
          have e2 : 2 * p * v - 2 * p * u = 2 * p * (v - u) := (Nat.mul_sub_left_distrib (2 * p) v u).symm
          rw [Nat.mul_add, Nat.mul_one] at hle
          have : 2 * p * i ≤ 2 * p * j := Nat.mul_le_mul_left (2 * p) (by omega)
          have : 2 * p * u ≤ 2 * p * v := Nat.mul_le_mul_left (2 * p) (by omega)
          omega
        · omega
    -- Hence `((j*j)%p : Int) - ((i*i)%p : Int) = ((v*v)%p : Int) - ((u*u)%p : Int)`,
    -- so `((j*j)%p + (u*u)%p) % p = ((v*v)%p + (i*i)%p) % p`, hence `(j*j + u*u) % p = (v*v + i*i) % p`.
    have hrem : (j * j) % p + (u * u) % p = (v * v) % p + (i * i) % p := by
      have e1 : 2 * p * j - 2 * p * i = 2 * p * (j - i) := (Nat.mul_sub_left_distrib (2 * p) j i).symm
      have e2 : 2 * p * v - 2 * p * u = 2 * p * (v - u) := (Nat.mul_sub_left_distrib (2 * p) v u).symm
      rw [hdi] at e1
      have hlin : 2 * p * j - 2 * p * i = 2 * p * v - 2 * p * u := by rw [e1, e2]
      have hle1 : 2 * p * i ≤ 2 * p * j := Nat.mul_le_mul_left (2 * p) (by omega)
      have hle2 : 2 * p * u ≤ 2 * p * v := Nat.mul_le_mul_left (2 * p) (by omega)
      unfold erdosTuranNat at h1 h2
      omega
    have hmod_eq : (j * j + u * u) % p = (v * v + i * i) % p := by
      rw [Nat.add_mod, hrem, ← Nat.add_mod]
    -- Let `d = j - i = v - u` (`0 < d < p`). Since `i ≠ u` (else `j = v`), WLOG check `u < i` or `i < u`.
    have hiu_ne : i ≠ u := by
      intro h; subst h; have : j = v := by omega
      exact hne.elim (fun h1 => h1 rfl) (fun h2 => h2 this)
    -- Identity in `Nat`: if `u < i`, then `(j*j + u*u) = (v*v + i*i) + 2 * d * (i - u)`!
    have hcontra : ∀ a b c d_diff, a < b → b < p → c < a →
        (b * b + c * c) % p = ((c + d_diff) * (c + d_diff) + a * a) % p →
        b = a + d_diff → 0 < d_diff → d_diff < p → False := by
      intro a b c d_diff hab hb hca hmeq hbd hd0 hdp
      have hdiff_id : b * b + c * c = (c + d_diff) * (c + d_diff) + a * a + d_diff * (2 * (a - c)) := by
        subst hbd
        have h1 : (a + d_diff) * (a + d_diff) = a * a + 2 * a * d_diff + d_diff * d_diff := by
          rw [Nat.add_mul, Nat.mul_add, Nat.mul_add, Nat.mul_comm d_diff a, Nat.two_mul, Nat.add_mul]; omega
        have h2 : (c + d_diff) * (c + d_diff) = c * c + 2 * c * d_diff + d_diff * d_diff := by
          rw [Nat.add_mul, Nat.mul_add, Nat.mul_add, Nat.mul_comm d_diff c, Nat.two_mul, Nat.add_mul]; omega
        have h3 : d_diff * (2 * (a - c)) = 2 * a * d_diff - 2 * c * d_diff := by
          have : 2 * (a - c) = 2 * a - 2 * c := Nat.mul_sub_left_distrib 2 a c
          rw [this, Nat.mul_sub_left_distrib, Nat.mul_comm d_diff (2 * a), Nat.mul_comm d_diff (2 * c)]
        have h4 : 2 * c * d_diff ≤ 2 * a * d_diff := Nat.mul_le_mul_right d_diff (by omega)
        omega
      rw [hdiff_id] at hmeq
      have hzero : (d_diff * (2 * (a - c))) % p = 0 := by
        let X := (c + d_diff) * (c + d_diff) + a * a
        let Y := d_diff * (2 * (a - c))
        have hm1 : (X + Y) % p = (X % p + Y % p) % p := Nat.add_mod X Y p
        have hmeq' : (X % p + Y % p) % p = X % p := by
          dsimp only [X, Y] at hm1 ⊢; rw [← hm1]; exact hmeq
        have hlt1 : X % p < p := Nat.mod_lt X (by omega)
        have hlt2 : Y % p < p := Nat.mod_lt Y (by omega)
        by_cases hsum : X % p + Y % p < p
        · rw [Nat.mod_eq_of_lt hsum] at hmeq'; dsimp only [Y] at hmeq'; omega
        · have hsub : (X % p + Y % p) % p = X % p + Y % p - p := by
            rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
          rw [hsub] at hmeq'; omega
      have h2ac_nz : (2 * (a - c)) % p ≠ 0 := hp.2.2 2 (a - c) (by omega) (by omega) (by omega) (by omega)
      have h2ac_lt : (2 * (a - c)) % p < p := Nat.mod_lt _ (by omega)
      have hprod_nz : (d_diff * ((2 * (a - c)) % p)) % p ≠ 0 :=
        hp.2.2 d_diff ((2 * (a - c)) % p) hd0 hdp (by omega) h2ac_lt
      rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod] at hprod_nz
      exact hprod_nz hzero
    by_cases hui : u < i
    · exact hcontra i j u (j - i) hij hj hui (by rw [show u + (j - i) = v by omega]; exact hmod_eq) (by omega) (by omega) (by omega)
    · exact hcontra u v i (v - u) huv hv (by omega) (by rw [show i + (v - u) = j by omega]; exact hmod_eq.symm) (by omega) (by omega) (by omega)
  have hlen : erdosTuranNat p (p - 1) = 2 * p * p - 2 * p + 1 := by
    unfold erdosTuranNat
    have hsq : (p - 1) * (p - 1) = (p - 2) * p + 1 := by
      have h1 : (p - 1) * (p - 1) + 2 * p = p * p + 1 := by
        have e : p = (p - 1) + 1 := by omega
        calc (p - 1) * (p - 1) + 2 * p
            = (p - 1) * (p - 1) + 2 * ((p - 1) + 1) := by rw [← e]
          _ = ((p - 1) + 1) * ((p - 1) + 1) + 1 := by
                rw [Nat.add_mul, Nat.mul_add, Nat.mul_add]; omega
          _ = p * p + 1 := by rw [← e]
      have h2 : (p - 2) * p + 2 * p = p * p := by
        have : (p - 2) * p + 2 * p = ((p - 2) + 2) * p := (Nat.add_mul (p - 2) 2 p).symm
        rw [this, show p - 2 + 2 = p by omega]
      omega
    have hrem1 : ((p - 1) * (p - 1)) % p = 1 := by
      rw [hsq, Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega)]
    rw [hrem1]
    have hmul : 2 * p * (p - 1) = 2 * p * p - 2 * p := by
      rw [Nat.mul_sub_left_distrib, Nat.mul_one]
    omega
  refine ⟨⟨?_, hmono, hdist⟩, hdmin, hlen⟩
  unfold erdosTuranNat; simp

/-- Theorem 3 (Part 2 — Unconditional Quadratic-Length Non-Integral Family via Erdős–Turán):
    For any unique chamber optimum `A` with `A(nA - 1) ≤ p` and any odd prime `p`, gluing `A`
    onto `E_p` gives an `(nA + p)`-mark chamber whose EVERY optimal vertex carries the exact
    prefix `A` and has total length `≤ A(nA - 1) + 4*p^2 - 4*p + 3`. -/
theorem thm3_erdos_turan_decoupling {nA p : Nat} {A : Nat → Q}
    (hnA : 2 ≤ nA) (hA : UniqueChamberOpt nA A)
    (hp : IsOddPrime p) (hAp : qLe (A (nA - 1)) (qOfInt p)) :
    let B : Nat → Q := fun k => qOfInt (erdosTuranNat p k)
    let G := glueRuler nA A B (B (p - 1))
    IsRuler (nA + p) G ∧
    (∃ yMin, InChamber (nA + p) G yMin ∧
      ∀ w, InChamber (nA + p) G w → qLe (yMin (nA + p - 1)) (w (nA + p - 1))) ∧
    (∀ y, InChamber (nA + p) G y →
      (∀ w, InChamber (nA + p) G w → qLe (y (nA + p - 1)) (w (nA + p - 1))) →
      (∀ i, i < nA → qEq (y i) (A i)) ∧
      qLe (y (nA + p - 1)) (qAdd (A (nA - 1)) (qOfInt (2 * ((2 * p * p - 2 * p + 1 : Nat) : Int) + 1)))) := by
  intro B G
  have ⟨hET, hET_dmin, hET_len⟩ := erdosTuran_isIntGolomb hp
  have hB : IsRuler p B := intGolomb_to_isRuler (by have := hp.1; omega) hET
  have hdmin : ∀ i j, i < j → j < p → qLe (qAdd (A (nA - 1)) qOne) (qSub (B j) (B i)) := by
    intro i j hij hj
    have h1 : qLe (qAdd (A (nA - 1)) qOne) (qAdd (qOfInt p) qOne) := by
      unfold qLe qOfInt at hAp
      unfold qLe qAdd qOne qOfInt
      simp only [Nat.mul_one, Int.natCast_one, Int.mul_one, Int.one_mul, Int.add_mul] at hAp ⊢
      have := q_den_int_pos (A (nA - 1)); omega
    have h2 : qLe (qAdd (qOfInt p) qOne) (qSub (B j) (B i)) := by
      have hd := hET_dmin i j hij hj
      have hlt := hET.2.1 i j hij hj
      dsimp only [B]; unfold qLe qAdd qSub qOne qOfInt; simp; omega
    exact qLe_trans h1 h2
  have ⟨hGr, hdec⟩ := lemma3_universal_block_decoupling hnA (by have := hp.1; omega) hA hB hdmin
  refine ⟨hGr, exists_chamber_min (by have := hp.1; omega) hGr, ?_⟩
  intro y hy hopt
  have ⟨hpref, hlen⟩ := hdec y hy hopt
  refine ⟨hpref, qEq_congr_qLe (qEq_refl _) ?_ hlen⟩
  have h2eq : qEq (qAdd (qMul (qOfInt 2) (B (p - 1))) qOne)
                  (qOfInt (2 * ((2 * p * p - 2 * p + 1 : Nat) : Int) + 1)) := by
    dsimp only [B]; rw [hET_len]; unfold qEq qAdd qMul qOne qOfInt; simp
  exact qEq_add (qEq_refl _) h2eq

/-! ### Section 7: Certified Instances, Corollaries 1.1–1.2, Theorem 2, and Theorem 3 Concrete Family -/

/-- `qIsInt` respects rational equivalence `qEq`. -/
theorem qIsInt_congr {a b : Q} (h : qEq a b) (ha : qIsInt a) : qIsInt b := by
  rcases ha with ⟨z, hz⟩
  exact ⟨z, qEq_trans (qEq_symm h) hz⟩

/-- `qIsInt x` is equivalent to `(x.den : Int) ∣ x.num`. -/
theorem qIsInt_iff_dvd (x : Q) : qIsInt x ↔ (x.den : Int) ∣ x.num := by
  constructor
  · rintro ⟨z, hz⟩
    unfold qEq qOfInt at hz
    simp only [Int.natCast_one, Int.mul_one] at hz
    exact ⟨z, by rw [hz, Int.mul_comm]⟩
  · rintro ⟨z, hz⟩
    refine ⟨z, ?_⟩
    unfold qEq qOfInt
    simp only [Int.natCast_one, Int.mul_one]
    rw [hz, Int.mul_comm]

/-- Exact reduced denominator predicate: `x = a / d` in lowest terms (`gcd(|a|, d) = 1`, `0 < d`). -/
def qHasExactDen (x : Q) (d : Nat) : Prop :=
  ∃ (a : Int) (hd : 0 < d), Nat.gcd a.natAbs d = 1 ∧ qEq x ⟨a, d, hd⟩

/-- `qHasExactDen` respects rational equivalence `qEq`. -/
theorem qHasExactDen_congr {x y : Q} {d : Nat} (h : qEq x y) (hx : qHasExactDen x d) :
    qHasExactDen y d := by
  rcases hx with ⟨a, hd, hgcd, hxeq⟩
  exact ⟨a, hd, hgcd, qEq_trans (qEq_symm h) hxeq⟩

/-- Helper: integer divisibility by a `Nat` implies `Nat` divisibility of `.natAbs`. -/
theorem nat_dvd_natAbs_of_int_dvd {d : Nat} {a : Int} (h : (d : Int) ∣ a) : d ∣ a.natAbs := by
  rcases h with ⟨k, hk⟩
  refine ⟨k.natAbs, ?_⟩
  have h1 : a.natAbs = ((d : Int) * k).natAbs := by rw [hk]
  rw [h1, Int.natAbs_mul, Int.natAbs_natCast]

/-- Helper: `Nat` divisibility of `.natAbs` implies integer divisibility. -/
theorem int_dvd_of_nat_dvd_natAbs {d : Nat} {a : Int} (h : d ∣ a.natAbs) : (d : Int) ∣ a := by
  rcases h with ⟨k, hk⟩
  cases a with
  | ofNat n =>
      have h1 : (Int.ofNat n).natAbs = n := rfl
      rw [h1] at hk
      exact ⟨(k : Int), by change (n : Int) = (d : Int) * (k : Int); rw [hk, Int.natCast_mul]⟩
  | negSucc n =>
      have h1 : (Int.negSucc n).natAbs = n + 1 := rfl
      rw [h1] at hk
      refine ⟨-(k : Int), ?_⟩
      change -(n + 1 : Int) = (d : Int) * -(k : Int)
      rw [Int.mul_neg, ← Int.natCast_mul, ← hk]
      omega

/-- Helper: `q ∣ m` in `Nat` implies `(m : Int) % (q : Int) = 0`. -/
theorem int_emod_zero_of_nat_dvd {q m : Nat} (h : q ∣ m) : (m : Int) % (q : Int) = 0 := by
  rcases h with ⟨k, hk⟩
  exact Int.emod_eq_zero_of_dvd ⟨(k : Int), by rw [hk, Int.natCast_mul]⟩

/-- Any rational with exact reduced denominator `d >= 2` is strictly non-integral (`¬ qIsInt x`). -/
theorem qHasExactDen_not_int {x : Q} {d : Nat} (hx : qHasExactDen x d) (hd2 : 2 ≤ d) :
    ¬ qIsInt x := by
  intro hint
  rcases hx with ⟨a, hd, hgcd, hxeq⟩
  have ha_int : (d : Int) ∣ a := (qIsInt_iff_dvd ⟨a, d, hd⟩).mp (qIsInt_congr hxeq hint)
  have hdvd : d ∣ a.natAbs := nat_dvd_natAbs_of_int_dvd ha_int
  have h1 : d ∣ Nat.gcd a.natAbs d := Nat.dvd_gcd hdvd (Nat.dvd_refl d)
  rw [hgcd] at h1
  have := Nat.le_of_dvd (by omega) h1
  omega

/-- Helper: `a ∣ b → a ∣ b * c`. -/
theorem nat_dvd_mul_left {a b c : Nat} (h : a ∣ b) : a ∣ b * c := by
  rcases h with ⟨k, hk⟩; exact ⟨k * c, by rw [hk, Nat.mul_assoc]⟩

/-- Helper: `a ∣ c → a ∣ b * c`. -/
theorem nat_dvd_mul_right {a b c : Nat} (h : a ∣ c) : a ∣ b * c := by
  rcases h with ⟨k, hk⟩; exact ⟨b * k, by rw [hk, Nat.mul_left_comm]⟩

/-- Nathanson Lattice Obstruction Lemma: if `qHasExactDen x d` and `Δ * x` is an integer (`0 < Δ`),
    then `d ∣ Δ` (and hence `d ≤ Δ`). -/
theorem qHasExactDen_dvd_of_mul_int {x : Q} {d Δ : Nat} (hx : qHasExactDen x d) (_hΔ : 0 < Δ)
    (hint : qIsInt (qMul (qOfInt Δ) x)) : d ∣ Δ := by
  rcases hx with ⟨a, hd, hgcd, hxeq⟩
  have hmul : qEq (qMul (qOfInt Δ) x) ⟨(Δ : Int) * a, d, hd⟩ := by
    refine qEq_trans (qEq_mul (qEq_refl _) hxeq) ?_
    unfold qEq qMul qOfInt; simp
  have hint2 : (d : Int) ∣ (Δ : Int) * a :=
    (qIsInt_iff_dvd ⟨(Δ : Int) * a, d, hd⟩).mp (qIsInt_congr hmul hint)
  have hdvd : d ∣ ((Δ : Int) * a).natAbs := nat_dvd_natAbs_of_int_dvd hint2
  rw [Int.natAbs_mul, Int.natAbs_natCast] at hdvd
  have hcop : Nat.Coprime d a.natAbs := by unfold Nat.Coprime; rw [Nat.gcd_comm]; exact hgcd
  exact hcop.dvd_of_dvd_mul_right hdvd

/-- Exact reduced denominator is uniquely determined by `x`. -/
theorem qHasExactDen_unique {x : Q} {d1 d2 : Nat} (h1 : qHasExactDen x d1) (h2 : qHasExactDen x d2) :
    d1 = d2 := by
  rcases h1 with ⟨a1, hd1, hgcd1, heq1⟩
  rcases h2 with ⟨a2, hd2, hgcd2, heq2⟩
  have heq : qEq ⟨a1, d1, hd1⟩ ⟨a2, d2, hd2⟩ := qEq_trans (qEq_symm heq1) heq2
  unfold qEq at heq; simp only at heq
  have h12 : d1 ∣ d2 := by
    have hd : (d1 : Int) ∣ a1 * (d2 : Int) := ⟨a2, by rw [heq, Int.mul_comm]⟩
    have hn := nat_dvd_natAbs_of_int_dvd hd
    rw [Int.natAbs_mul, Int.natAbs_natCast] at hn
    have hcop : Nat.Coprime d1 a1.natAbs := by unfold Nat.Coprime; rw [Nat.gcd_comm]; exact hgcd1
    exact hcop.dvd_of_dvd_mul_left hn
  have h21 : d2 ∣ d1 := by
    have hd : (d2 : Int) ∣ a2 * (d1 : Int) := ⟨a1, by rw [← heq, Int.mul_comm]⟩
    have hn := nat_dvd_natAbs_of_int_dvd hd
    rw [Int.natAbs_mul, Int.natAbs_natCast] at hn
    have hcop : Nat.Coprime d2 a2.natAbs := by unfold Nat.Coprime; rw [Nat.gcd_comm]; exact hgcd2
    exact hcop.dvd_of_dvd_mul_left hn
  exact Nat.dvd_antisymm h12 h21

/-- Chamber-doubling `L ↦ 2*L + 1` preserves any odd exact reduced denominator `d`. -/
theorem qHasExactDen_double_odd {L : Q} {d : Nat} (hodd : d % 2 = 1) (hL : qHasExactDen L d) :
    qHasExactDen (qAdd (qMul (qOfInt 2) L) qOne) d := by
  rcases hL with ⟨a, hd, hgcd, hLeq⟩
  refine ⟨2 * a + (d : Int), hd, ?_, ?_⟩
  · let g := Nat.gcd (2 * a + (d : Int)).natAbs d
    have hg_d : g ∣ d := Nat.gcd_dvd_right _ _
    have hg_num : g ∣ (2 * a + (d : Int)).natAbs := Nat.gcd_dvd_left _ _
    have hgi_d : (g : Int) ∣ (d : Int) := by rcases hg_d with ⟨k, hk⟩; exact ⟨k, by rw [hk, Int.natCast_mul]⟩
    have hgi_num : (g : Int) ∣ 2 * a + (d : Int) := int_dvd_of_nat_dvd_natAbs hg_num
    have hgi_2a : (g : Int) ∣ 2 * a := by
      rcases hgi_num with ⟨k1, hk1⟩; rcases hgi_d with ⟨k2, hk2⟩
      exact ⟨k1 - k2, by rw [Int.mul_sub]; omega⟩
    have hg_2a : g ∣ 2 * a.natAbs := by
      have := nat_dvd_natAbs_of_int_dvd hgi_2a
      rw [Int.natAbs_mul] at this; exact this
    have hg_odd : g % 2 = 1 := by
      rcases hg_d with ⟨k, hk⟩
      have hm : (g * k) % 2 = 1 := by rw [← hk]; exact hodd
      rw [Nat.mul_mod] at hm
      have hlt : g % 2 < 2 := Nat.mod_lt g (by omega)
      by_cases h0 : g % 2 = 0
      · rw [h0, Nat.zero_mul, Nat.zero_mod] at hm; omega
      · omega
    have hg_cop2 : Nat.Coprime g 2 := by
      unfold Nat.Coprime
      have h1 : Nat.gcd g 2 ∣ 2 := Nat.gcd_dvd_right g 2
      have h2 : Nat.gcd g 2 ∣ g := Nat.gcd_dvd_left g 2
      have hle : Nat.gcd g 2 ≤ 2 := Nat.le_of_dvd (by omega) h1
      have hpos : 0 < Nat.gcd g 2 := Nat.gcd_pos_of_pos_right g (by omega)
      by_cases h2eq : Nat.gcd g 2 = 2
      · rw [h2eq] at h2; rcases h2 with ⟨k, hk⟩; omega
      · omega
    have hg_a : g ∣ a.natAbs := hg_cop2.dvd_of_dvd_mul_left hg_2a
    have hg_1 : g ∣ Nat.gcd a.natAbs d := Nat.dvd_gcd hg_a hg_d
    rw [hgcd] at hg_1
    exact Nat.eq_one_of_dvd_one hg_1
  · have h2L : qEq (qMul (qOfInt 2) L) ⟨2 * a, d, hd⟩ := by
      refine qEq_trans (qEq_mul (qEq_refl _) hLeq) ?_; unfold qEq qMul qOfInt; simp
    exact qEq_trans (qEq_add h2L (qOne_same_den hd)) qAdd_same_den

/-- Simple primality helper for small primes `2, 3, 5, 7`. -/
def IsSmallPrime (q : Nat) : Prop :=
  2 ≤ q ∧ (∀ g, g ∣ q → g = 1 ∨ g = q) ∧ (∀ u v, q ∣ u * v → q ∣ u ∨ q ∣ v)

theorem smallPrime_coprime_of_not_dvd {q m : Nat} (hq : IsSmallPrime q) (hnd : ¬ q ∣ m) :
    Nat.Coprime m q := by
  unfold Nat.Coprime
  have hd : Nat.gcd m q ∣ q := Nat.gcd_dvd_right m q
  rcases hq.2.1 _ hd with h1 | hqeq
  · exact h1
  · exfalso; apply hnd; rw [← hqeq]; exact Nat.gcd_dvd_left m q

theorem smallPrime_coprime_pow {q m : Nat} (hq : IsSmallPrime q) (hnd : ¬ q ∣ m) :
    ∀ k, Nat.Coprime m (q ^ k)
  | 0 => by simp [Nat.Coprime]
  | k + 1 => by
      rw [Nat.pow_succ]
      exact (smallPrime_coprime_pow hq hnd k).mul_right (smallPrime_coprime_of_not_dvd hq hnd)

/-- Helper: verify `IsSmallPrime q` by checking finite residue tables (`decide`). -/
def checkSmallPrime (q : Nat) : Bool :=
  decide (2 ≤ q) &&
  allFin (q + 1) (fun g => if g = 0 then true else if q % g == 0 then (g == 1 || g == q) else true) &&
  allFin q (fun a => allFin q (fun b => if (a * b) % q == 0 then (a == 0 || b == 0) else true))

theorem checkSmallPrime_sound (q : Nat) (h : checkSmallPrime q = true) : IsSmallPrime q := by
  unfold checkSmallPrime at h
  simp only [Bool.and_eq_true, decide_eq_true_eq, allFin_iff, beq_iff_eq] at h
  rcases h with ⟨⟨hq2, hdiv⟩, hmul⟩
  refine ⟨hq2, ?_, ?_⟩
  · intro g hg
    have hg_le : g ≤ q := Nat.le_of_dvd (by omega) hg
    have hg_pos : 0 < g := Nat.pos_of_dvd_of_pos hg (by omega)
    have hstep := hdiv g (by omega)
    have hne : g ≠ 0 := by omega
    have hmod : q % g = 0 := Nat.mod_eq_zero_of_dvd hg
    simp only [hne, ↓reduceIte, hmod, Bool.or_eq_true, beq_iff_eq] at hstep
    exact hstep
  · intro u v huv
    have hmod : (u * v) % q = 0 := Nat.mod_eq_zero_of_dvd huv
    rw [Nat.mul_mod] at hmod
    have hu_lt : u % q < q := Nat.mod_lt u (by omega)
    have hv_lt : v % q < q := Nat.mod_lt v (by omega)
    have hstep := hmul (u % q) hu_lt (v % q) hv_lt
    simp only [hmod, ↓reduceIte, Bool.or_eq_true, beq_iff_eq] at hstep
    rcases hstep with hu0 | hv0
    · exact Or.inl (Nat.dvd_of_mod_eq_zero hu0)
    · exact Or.inr (Nat.dvd_of_mod_eq_zero hv0)

theorem isSmallPrime_2 : IsSmallPrime 2 := checkSmallPrime_sound 2 (by decide)
theorem isSmallPrime_3 : IsSmallPrime 3 := checkSmallPrime_sound 3 (by decide)
theorem isSmallPrime_5 : IsSmallPrime 5 := checkSmallPrime_sound 5 (by decide)
theorem isSmallPrime_7 : IsSmallPrime 7 := checkSmallPrime_sound 7 (by decide)

/-- Helper: integer non-divisibility `(q : Int) ∤ a` iff `¬ q ∣ a.natAbs`. -/
theorem not_nat_dvd_natAbs_iff {q : Nat} {a : Int} :
    (¬ q ∣ a.natAbs) ↔ a % (q : Int) ≠ 0 := by
  constructor
  · intro hnd hmod
    apply hnd
    exact nat_dvd_natAbs_of_int_dvd (Int.dvd_of_emod_eq_zero hmod)
  · intro hnz hd
    exact hnz (Int.emod_eq_zero_of_dvd (int_dvd_of_nat_dvd_natAbs hd))

/-- Helper: `Nat` coprimality `Nat.Coprime m q` implies `(m : Int) % q ≠ 0` when `2 ≤ q`. -/
theorem int_emod_ne_zero_of_coprime {m q : Nat} (hq : 2 ≤ q) (hc : Nat.Coprime m q) :
    (m : Int) % (q : Int) ≠ 0 := by
  have hnd : ¬ q ∣ m := by
    intro hd
    have h1 : q ∣ Nat.gcd m q := Nat.dvd_gcd hd (Nat.dvd_refl q)
    rw [hc] at h1
    have := Nat.le_of_dvd (by omega) h1
    omega
  intro h0
  have hd : q ∣ (m : Int).natAbs := nat_dvd_natAbs_of_int_dvd (Int.dvd_of_emod_eq_zero h0)
  rw [Int.natAbs_natCast] at hd
  exact hnd hd

/-- Helper: `Nat.Coprime (b ^ k) q` whenever `Nat.Coprime b q`. -/
theorem coprime_pow_left {b q : Nat} (h : Nat.Coprime b q) : ∀ k, Nat.Coprime (b ^ k) q
  | 0 => by simp [Nat.Coprime]
  | k + 1 => by rw [Nat.pow_succ]; exact (coprime_pow_left h k).mul_left h

/-- Helper: integer `a` is coprime to `2^e2 * 3^e3 * 5^e5 * 7^e7` whenever each active prime does not divide `a`. -/
theorem coprime_smooth_2357 {a : Int} {e2 e3 e5 e7 : Nat}
    (h2 : 0 < e2 → a % 2 ≠ 0) (h3 : 0 < e3 → a % 3 ≠ 0)
    (h5 : 0 < e5 → a % 5 ≠ 0) (h7 : 0 < e7 → a % 7 ≠ 0) :
    Nat.gcd a.natAbs (2 ^ e2 * 3 ^ e3 * 5 ^ e5 * 7 ^ e7) = 1 := by
  have hc2 : Nat.Coprime a.natAbs (2 ^ e2) := by
    cases e2 with
    | zero => simp [Nat.Coprime]
    | succ k => exact smallPrime_coprime_pow isSmallPrime_2 (not_nat_dvd_natAbs_iff.mpr (h2 (by omega))) (k + 1)
  have hc3 : Nat.Coprime a.natAbs (3 ^ e3) := by
    cases e3 with
    | zero => simp [Nat.Coprime]
    | succ k => exact smallPrime_coprime_pow isSmallPrime_3 (not_nat_dvd_natAbs_iff.mpr (h3 (by omega))) (k + 1)
  have hc5 : Nat.Coprime a.natAbs (5 ^ e5) := by
    cases e5 with
    | zero => simp [Nat.Coprime]
    | succ k => exact smallPrime_coprime_pow isSmallPrime_5 (not_nat_dvd_natAbs_iff.mpr (h5 (by omega))) (k + 1)
  have hc7 : Nat.Coprime a.natAbs (7 ^ e7) := by
    cases e7 with
    | zero => simp [Nat.Coprime]
    | succ k => exact smallPrime_coprime_pow isSmallPrime_7 (not_nat_dvd_natAbs_iff.mpr (h7 (by omega))) (k + 1)
  exact ((hc2.mul_right hc3).mul_right hc5).mul_right hc7

/-! #### Embedded Exact Rational Certificates (5 Base Rulers + 6 Amplifier Blocks) -/

def certOGR4 : FixedCert := {
  n := 4
  D := 1
  marks := [0, 1, 4, 6]
  order := [(0, 1), (2, 3), (1, 2), (0, 2), (1, 3), (0, 3)]
  basisIdx := [0, 1, 2]
  u := [3, 2, 1]
  markCoeffs := [
    [1, 0, 0],
    [2, 1, 1],
    [3, 2, 1]
  ]
}

def certOGR5 : FixedCert := {
  n := 5
  D := 1
  marks := [0, 1, 4, 9, 11]
  order := [(0, 1), (3, 4), (1, 2), (0, 2), (2, 3), (2, 4), (1, 3), (0, 3), (1, 4), (0, 4)]
  basisIdx := [0, 1, 2, 4]
  u := [5, 3, 2, 1]
  markCoeffs := [
    [1, 0, 0, 0],
    [2, 1, 1, 0],
    [4, 2, 2, 1],
    [5, 3, 2, 1]
  ]
}

def certP7 : FixedCert := {
  n := 7
  D := 2
  marks := [0, 18, 28, 33, 40, 64, 84]
  order := [(2, 3), (3, 4), (1, 2), (2, 4), (1, 3), (0, 1), (5, 6), (1, 4), (4, 5), (0, 2), (3, 5), (0, 3), (2, 5), (0, 4), (4, 6), (1, 5), (3, 6), (2, 6), (0, 5), (1, 6), (0, 6)]
  basisIdx := [1, 3, 6, 7, 8, 11]
  u := [16, 8, 14, 12, 18, 16]
  markCoeffs := [
    [4, 2, 2, 2, 4, 4],
    [6, 2, 4, 4, 6, 6],
    [6, 3, 5, 5, 7, 7],
    [8, 4, 6, 6, 8, 8],
    [12, 6, 10, 10, 14, 12],
    [16, 8, 14, 12, 18, 16]
  ]
}

def certP8q3 : FixedCert := {
  n := 8
  D := 3
  marks := [0, 7, 17, 31, 59, 79, 115, 154]
  order := [(0, 1), (1, 2), (2, 3), (0, 2), (4, 5), (1, 3), (3, 4), (0, 3), (5, 6), (6, 7), (2, 4), (3, 5), (1, 4), (4, 6), (0, 4), (2, 5), (1, 5), (5, 7), (0, 5), (3, 6), (4, 7), (2, 6), (1, 6), (0, 6), (3, 7), (2, 7), (1, 7), (0, 7)]
  basisIdx := [1, 3, 4, 7, 9, 10, 17]
  u := [11, 26, 25, 13, 19, 38, 22]
  markCoeffs := [
    [-1, 2, 1, 1, 1, 2, 1],
    [1, 4, 2, 2, 2, 4, 2],
    [2, 5, 4, 4, 4, 8, 4],
    [4, 10, 8, 5, 8, 16, 8],
    [5, 14, 13, 7, 10, 20, 10],
    [8, 20, 19, 10, 13, 29, 16],
    [11, 26, 25, 13, 19, 38, 22]
  ]
}

def certP8q2 : FixedCert := {
  n := 8
  D := 2
  marks := [0, 2, 11, 24, 50, 55, 84, 91]
  order := [(0, 1), (4, 5), (6, 7), (1, 2), (0, 2), (2, 3), (1, 3), (0, 3), (3, 4), (5, 6), (3, 5), (4, 6), (5, 7), (2, 4), (4, 7), (2, 5), (1, 4), (0, 4), (1, 5), (0, 5), (3, 6), (3, 7), (2, 6), (2, 7), (1, 6), (0, 6), (1, 7), (0, 7)]
  basisIdx := [0, 2, 3, 5, 8, 10, 14]
  u := [21, 14, 21, 15, 4, 7, 9]
  markCoeffs := [
    [2, 0, 0, 0, 0, 0, 0],
    [3, 2, 3, 1, 0, 1, 1],
    [6, 4, 6, 4, 0, 2, 2],
    [12, 8, 12, 8, 2, 4, 4],
    [13, 8, 13, 9, 2, 5, 5],
    [20, 12, 20, 14, 4, 6, 8],
    [21, 14, 21, 15, 4, 7, 9]
  ]
}

def certB8_3 : BlockCert := {
  n := 8
  D := 3
  t0 := 1
  sNum := 3
  sDen := 1
  m0 := [0, 6, 9, 18, 39, 57, 81, 108]
  ms := [0, 3, 6, 9, 18, 26, 36, 46]
  order := [(1, 2), (0, 1), (2, 3), (0, 2), (1, 3), (4, 5), (0, 3), (3, 4), (5, 6), (6, 7), (2, 4), (1, 4), (3, 5), (0, 4), (4, 6), (2, 5), (5, 7), (1, 5), (0, 5), (3, 6), (4, 7), (2, 6), (1, 6), (0, 6), (3, 7), (2, 7), (1, 7), (0, 7)]
  basisIdx := [0, 1, 2, 7, 14, 9, 16]
  u := [46, 31, 16, 8, 4, 2, 1]
  markCoeffs := [
    [3, 3, 0, 0, 0, 0, 0],
    [6, 3, 0, 0, 0, 0, 0],
    [9, 6, 3, 0, 0, 0, 0],
    [18, 12, 6, 3, 0, 0, 0],
    [26, 17, 8, 4, 2, 1, -1],
    [36, 24, 12, 6, 3, 0, 0],
    [46, 31, 16, 8, 4, 2, 1]
  ]
}

def certB11_7 : BlockCert := {
  n := 11
  D := 7
  t0 := 0
  sNum := 11
  sDen := 2
  m0 := [0, 7, 35, 77, 161, 185, 294, 308, 342, 397, 438]
  ms := [0, 7, 14, 28, 56, 65, 98, 105, 116, 134, 145]
  order := [(0, 1), (6, 7), (1, 2), (4, 5), (7, 8), (9, 10), (0, 2), (2, 3), (6, 8), (8, 9), (1, 3), (0, 3), (3, 4), (7, 9), (8, 10), (5, 6), (6, 9), (3, 5), (5, 7), (7, 10), (2, 4), (4, 6), (6, 10), (4, 7), (1, 4), (2, 5), (5, 8), (0, 4), (1, 5), (4, 8), (0, 5), (5, 9), (3, 6), (3, 7), (4, 9), (5, 10), (2, 6), (3, 8), (4, 10), (2, 7), (1, 6), (0, 6), (1, 7), (2, 8), (0, 7), (3, 9), (1, 8), (0, 8), (3, 10), (2, 9), (1, 9), (2, 10), (0, 9), (1, 10), (0, 10)]
  basisIdx := [0, 1, 21, 24, 7, 12, 19, 26, 5, 9]
  u := [145, 78, 77, 67, 40, 20, 6, 3, 1, 1]
  markCoeffs := [
    [7, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    [14, 7, 7, 7, 0, 0, 0, 0, 0, 0],
    [28, 14, 14, 14, 7, 0, 0, 0, 0, 0],
    [56, 28, 28, 28, 14, 7, 0, 0, 0, 0],
    [65, 34, 35, 31, 16, 8, 1, -3, -1, -1],
    [98, 49, 56, 49, 28, 14, 0, 0, 0, 0],
    [105, 56, 56, 49, 28, 14, 0, 0, 0, 0],
    [116, 61, 63, 55, 32, 16, 2, 1, -2, -2],
    [134, 73, 70, 61, 36, 18, 4, 2, -4, 3],
    [145, 78, 77, 67, 40, 20, 6, 3, 1, 1]
  ]
}

def certB13_2 : BlockCert := {
  n := 13
  D := 4
  t0 := 10
  sNum := 2
  sDen := 1
  m0 := [0, 8, 24, 152, 224, 252, 356, 420, 512, 536, 592, 596, 644]
  ms := [0, 4, 9, 46, 67, 76, 106, 125, 152, 159, 174, 178, 189]
  order := [(10, 11), (0, 1), (1, 2), (8, 9), (0, 2), (4, 5), (11, 12), (10, 12), (9, 10), (9, 11), (6, 7), (3, 4), (8, 10), (8, 11), (7, 8), (3, 5), (5, 6), (9, 12), (7, 9), (2, 3), (8, 12), (4, 6), (1, 3), (0, 3), (6, 8), (5, 7), (7, 10), (7, 11), (6, 9), (4, 7), (2, 4), (3, 6), (1, 4), (7, 12), (0, 4), (2, 5), (6, 10), (6, 11), (1, 5), (0, 5), (5, 8), (3, 7), (5, 9), (6, 12), (4, 8), (4, 9), (2, 6), (5, 10), (5, 11), (1, 6), (0, 6), (3, 8), (4, 10), (4, 11), (3, 9), (5, 12), (2, 7), (1, 7), (4, 12), (0, 7), (3, 10), (3, 11), (2, 8), (3, 12), (1, 8), (2, 9), (0, 8), (1, 9), (0, 9), (2, 10), (2, 11), (1, 10), (1, 11), (0, 10), (0, 11), (2, 12), (1, 12), (0, 12)]
  basisIdx := [0, 10, 16, 1, 38, 8, 20, 24, 26, 5, 17, 30]
  u := [189, 71, 66, 59, 59, 50, 33, 33, 30, 22, 21, 11]
  markCoeffs := [
    [4, 0, 0, 4, 0, 0, 0, 0, 0, 0, 0, 0],
    [9, 3, 2, 3, 3, 2, 1, 1, 2, -2, 1, -1],
    [46, 18, 16, 14, 14, 12, 6, 6, 8, 4, 6, 2],
    [67, 25, 22, 21, 21, 18, 11, 11, 10, 6, 7, 5],
    [76, 28, 24, 24, 24, 20, 12, 12, 12, 8, 8, 4],
    [106, 38, 36, 34, 34, 28, 18, 18, 16, 12, 10, 6],
    [125, 47, 42, 39, 39, 34, 21, 21, 18, 14, 13, 7],
    [152, 56, 52, 48, 48, 40, 24, 28, 24, 16, 16, 8],
    [159, 61, 54, 49, 49, 42, 27, 27, 26, 18, 15, 9],
    [174, 66, 60, 54, 54, 48, 30, 30, 28, 20, 18, 10],
    [178, 66, 60, 54, 54, 48, 30, 30, 28, 20, 18, 10],
    [189, 71, 66, 59, 59, 50, 33, 33, 30, 22, 21, 11]
  ]
}

def certB14_3 : BlockCert := {
  n := 14
  D := 3
  t0 := 1
  sNum := 1
  sDen := 1
  m0 := [0, 22, 25, 107, 186, 283, 313, 401, 407, 450, 463, 516, 646, 674]
  ms := [0, 5, 8, 31, 54, 83, 92, 118, 121, 132, 137, 153, 191, 199]
  order := [(1, 2), (7, 8), (9, 10), (0, 1), (0, 2), (12, 13), (5, 6), (8, 9), (7, 9), (10, 11), (8, 10), (7, 10), (9, 11), (3, 4), (2, 3), (1, 3), (6, 7), (6, 8), (4, 5), (0, 3), (8, 11), (7, 11), (5, 7), (5, 8), (4, 6), (11, 12), (6, 9), (6, 10), (11, 13), (2, 4), (1, 4), (5, 9), (3, 5), (5, 10), (10, 12), (0, 4), (9, 12), (6, 11), (3, 6), (10, 13), (4, 7), (4, 8), (9, 13), (5, 11), (8, 12), (7, 12), (2, 5), (1, 5), (4, 9), (8, 13), (7, 13), (4, 10), (0, 5), (2, 6), (1, 6), (3, 7), (3, 8), (0, 6), (4, 11), (6, 12), (3, 9), (3, 10), (6, 13), (5, 12), (2, 7), (1, 7), (2, 8), (1, 8), (5, 13), (0, 7), (0, 8), (3, 11), (2, 9), (1, 9), (2, 10), (1, 10), (0, 9), (4, 12), (0, 10), (4, 13), (2, 11), (1, 11), (0, 11), (3, 12), (3, 13), (2, 12), (1, 12), (0, 12), (2, 13), (1, 13), (0, 13)]
  basisIdx := [0, 1, 16, 14, 29, 42, 31, 38, 34, 10, 35, 18, 5]
  u := [199, 78, 78, 55, 53, 43, 43, 32, 29, 21, 16, 14, 13]
  markCoeffs := [
    [5, 3, 3, 2, 1, 2, 2, 1, 1, 0, 2, 1, -1],
    [8, 3, 3, 2, 1, 2, 2, 1, 1, 0, 2, 1, -1],
    [31, 12, 12, 10, 8, 7, 7, 5, 5, 3, 4, 2, 1],
    [54, 21, 21, 15, 15, 12, 12, 9, 9, 6, 6, 3, 3],
    [83, 33, 33, 23, 22, 17, 17, 13, 13, 9, 8, 7, 5],
    [92, 36, 36, 26, 25, 20, 20, 16, 13, 9, 8, 7, 5],
    [118, 45, 48, 34, 32, 25, 25, 20, 17, 12, 10, 8, 7],
    [121, 48, 48, 34, 32, 25, 25, 20, 17, 12, 10, 8, 7],
    [132, 51, 51, 36, 36, 27, 30, 21, 21, 15, 12, 9, 9],
    [137, 54, 54, 38, 37, 29, 29, 22, 19, 15, 11, 10, 8],
    [153, 60, 60, 42, 42, 33, 33, 24, 21, 15, 12, 12, 9],
    [191, 75, 75, 53, 52, 41, 41, 31, 28, 21, 14, 13, 11],
    [199, 78, 78, 55, 53, 43, 43, 32, 29, 21, 16, 14, 13]
  ]
}

def certB13_5 : BlockCert := {
  n := 13
  D := 5
  t0 := 0
  sNum := 5
  sDen := 2
  m0 := [0, 5, 35, 110, 180, 210, 290, 335, 425, 435, 475, 495, 520]
  ms := [0, 5, 12, 36, 55, 65, 89, 104, 130, 135, 147, 153, 159]
  order := [(0, 1), (8, 9), (10, 11), (11, 12), (1, 2), (4, 5), (0, 2), (9, 10), (10, 12), (6, 7), (8, 10), (9, 11), (3, 4), (8, 11), (2, 3), (5, 6), (9, 12), (7, 8), (8, 12), (3, 5), (7, 9), (1, 3), (4, 6), (0, 3), (5, 7), (6, 8), (7, 10), (2, 4), (6, 9), (4, 7), (7, 11), (1, 4), (2, 5), (3, 6), (0, 4), (7, 12), (6, 10), (1, 5), (6, 11), (0, 5), (5, 8), (3, 7), (5, 9), (6, 12), (4, 8), (2, 6), (4, 9), (5, 10), (1, 6), (5, 11), (0, 6), (4, 10), (2, 7), (5, 12), (3, 8), (4, 11), (3, 9), (1, 7), (0, 7), (4, 12), (3, 10), (3, 11), (2, 8), (2, 9), (3, 12), (1, 8), (0, 8), (1, 9), (0, 9), (2, 10), (2, 11), (1, 10), (0, 10), (2, 12), (1, 11), (0, 11), (1, 12), (0, 12)]
  basisIdx := [0, 1, 21, 19, 40, 30, 35, 16, 7, 15, 8, 3]
  u := [159, 87, 72, 58, 29, 24, 24, 14, 14, 14, 13, 12]
  markCoeffs := [
    [5, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    [12, 6, 6, 4, 2, 2, 2, 2, -3, 2, -1, 1],
    [36, 18, 18, 12, 6, 6, 6, 1, 1, 1, 2, 3],
    [55, 30, 25, 20, 10, 10, 5, 5, 5, 5, 5, 5],
    [65, 35, 30, 25, 10, 10, 10, 5, 5, 5, 5, 5],
    [89, 47, 42, 33, 14, 14, 14, 4, 9, 9, 8, 7],
    [104, 57, 47, 38, 19, 14, 14, 9, 9, 9, 8, 7],
    [130, 70, 60, 50, 25, 20, 20, 10, 10, 10, 10, 10],
    [135, 75, 60, 50, 25, 20, 20, 10, 10, 10, 10, 10],
    [147, 81, 66, 54, 27, 22, 22, 12, 12, 12, 9, 11],
    [153, 84, 69, 56, 28, 23, 23, 13, 13, 13, 11, 9],
    [159, 87, 72, 58, 29, 24, 24, 14, 14, 14, 13, 12]
  ]
}

def certB15_7 : BlockCert := {
  n := 15
  D := 7
  t0 := 12
  sNum := 8
  sDen := 1
  m0 := [0, 33, 156, 251, 467, 481, 509, 616, 813, 906, 992, 1128, 1196, 1203, 1257]
  ms := [0, 9, 40, 64, 114, 121, 128, 154, 202, 228, 247, 279, 295, 302, 311]
  order := [(12, 13), (4, 5), (5, 6), (0, 1), (13, 14), (4, 6), (12, 14), (11, 12), (9, 10), (11, 13), (2, 3), (8, 9), (6, 7), (1, 2), (11, 14), (10, 11), (5, 7), (4, 7), (0, 2), (8, 10), (7, 8), (10, 12), (3, 4), (9, 11), (10, 13), (1, 3), (3, 5), (0, 3), (3, 6), (10, 14), (9, 12), (7, 9), (9, 13), (6, 8), (2, 4), (8, 11), (2, 5), (5, 8), (9, 14), (4, 8), (2, 6), (3, 7), (7, 10), (8, 12), (8, 13), (6, 9), (1, 4), (5, 9), (8, 14), (1, 5), (4, 9), (2, 7), (0, 4), (1, 6), (6, 10), (0, 5), (7, 11), (5, 10), (0, 6), (4, 10), (3, 8), (7, 12), (1, 7), (7, 13), (6, 11), (0, 7), (7, 14), (5, 11), (2, 8), (3, 9), (4, 11), (6, 12), (6, 13), (5, 12), (5, 13), (4, 12), (3, 10), (6, 14), (4, 13), (2, 9), (5, 14), (1, 8), (4, 14), (0, 8), (2, 10), (3, 11), (1, 9), (0, 9), (3, 12), (3, 13), (1, 10), (2, 11), (0, 10), (3, 14), (2, 12), (2, 13), (1, 11), (2, 14), (0, 11), (1, 12), (1, 13), (0, 12), (0, 13), (1, 14), (0, 14)]
  basisIdx := [0, 1, 34, 37, 33, 18, 29, 28, 25, 54, 32, 7, 21, 15]
  u := [311, 228, 171, 114, 76, 57, 55, 50, 45, 45, 38, 32, 19, 16]
  markCoeffs := [
    [9, 12, 9, 6, 4, 3, -3, -4, -5, 2, 2, -2, 1, -1],
    [40, 30, 19, 15, 10, 11, 3, 4, 5, 5, 5, 2, 6, 1],
    [64, 48, 36, 24, 16, 12, 9, 5, 8, 8, 8, 6, 4, 3],
    [114, 82, 65, 41, 32, 24, 18, 17, 16, 16, 16, 12, 8, 6],
    [121, 89, 65, 41, 32, 24, 18, 17, 16, 16, 16, 12, 8, 6],
    [128, 96, 72, 48, 32, 24, 18, 17, 16, 16, 16, 12, 8, 6],
    [154, 112, 84, 56, 42, 28, 21, 21, 21, 21, 21, 14, 14, 7],
    [202, 148, 111, 74, 54, 37, 33, 30, 27, 27, 27, 22, 10, 11],
    [228, 164, 123, 82, 57, 41, 36, 34, 32, 32, 25, 24, 16, 12],
    [247, 180, 135, 90, 60, 45, 39, 38, 37, 37, 30, 26, 15, 13],
    [279, 204, 153, 102, 68, 51, 47, 44, 41, 41, 34, 29, 17, 18],
    [295, 216, 162, 108, 72, 54, 51, 47, 43, 43, 36, 34, 18, 17],
    [302, 216, 162, 108, 72, 54, 51, 47, 43, 43, 36, 34, 18, 17],
    [311, 228, 171, 114, 76, 57, 55, 50, 45, 45, 38, 32, 19, 16]
  ]
}

theorem certOGR4_valid : certOGR4.check = true := by decide
theorem certOGR5_valid : certOGR5.check = true := by decide
theorem certP7_valid : certP7.check = true := by decide
theorem certP8q3_valid : certP8q3.check = true := by decide
theorem certP8q2_valid : certP8q2.check = true := by decide

theorem certB8_3_valid : certB8_3.check = true := by decide
theorem certB11_7_valid : certB11_7.check = true := by decide
theorem certB13_2_valid : certB13_2.check = true := by decide
theorem certB14_3_valid : certB14_3.check = true := by decide
theorem certB13_5_valid : certB13_5.check = true := by decide
theorem certB15_7_valid : certB15_7.check = true := by decide

/-- Certified base ruler `OGR_4 = (0, 1, 4, 6)`: unique chamber optimum of length `6`. -/
theorem ogr4_uniqueOpt : UniqueChamberOpt 4 (certOGR4.marksQ (by decide)) :=
  (FixedCert.sound certOGR4 certOGR4_valid).2

/-- Certified base ruler `OGR_5 = (0, 1, 4, 9, 11)`: unique chamber optimum of length `11`. -/
theorem ogr5_uniqueOpt : UniqueChamberOpt 5 (certOGR5.marksQ (by decide)) :=
  (FixedCert.sound certOGR5 certOGR5_valid).2

/-- Certified base ruler `P_7 = (0, 9, 14, 33/2, 20, 32, 42)` (Notik's `n=7` witness):
    unique chamber optimum with half-integral mark `33/2` and integer length `42`. -/
theorem p7_uniqueOpt : UniqueChamberOpt 7 (certP7.marksQ (by decide)) :=
  (FixedCert.sound certP7 certP7_valid).2

/-- Certified base ruler `P_8^(3) = (0, 7/3, 17/3, 31/3, 59/3, 79/3, 115/3, 154/3)`:
    unique chamber optimum of strictly fractional length `154/3`. -/
theorem p8_q3_uniqueOpt : UniqueChamberOpt 8 (certP8q3.marksQ (by decide)) :=
  (FixedCert.sound certP8q3 certP8q3_valid).2

/-- Certified base ruler `P_8^(2) = (0, 1, 11/2, 12, 25, 55/2, 42, 91/2)`:
    unique chamber optimum of strictly half-integral length `91/2`. -/
theorem p8_q2_uniqueOpt : UniqueChamberOpt 8 (certP8q2.marksQ (by decide)) :=
  (FixedCert.sound certP8q2 certP8q2_valid).2

/-- Corollary 1.1: For every `n ≥ 7`, there exists a unique `n`-mark chamber optimum with a
    strictly non-integral mark coordinate (specifically mark `3` equals `33/2`). -/
theorem cor1_1_all_n_ge_7 :
    ∀ n, 7 ≤ n → ∃ P : Nat → Q, UniqueChamberOpt n P ∧ ∃ i, i < n ∧ ¬ qIsInt (P i) := by
  intro n hn
  let k := n - 7
  have hnk : 7 + k = n := by omega
  let P := iterDouble 7 (certP7.marksQ (by decide)) k
  have hU : UniqueChamberOpt n P := by
    have h := thm1_iter_uniqueOpt (by omega : 2 ≤ 7) p7_uniqueOpt k
    rwa [hnk] at h
  refine ⟨P, hU, 3, by omega, ?_⟩
  have hmark : P 3 = certP7.marksQ (by decide) 3 := iterDouble_prefix k 3 (by omega)
  rw [hmark]
  intro hint
  have hdvd : (2 : Int) ∣ 33 := (qIsInt_iff_dvd (certP7.marksQ (by decide) 3)).mp hint
  rcases hdvd with ⟨m, hm⟩
  omega

/-- Corollary 1.2: For every `n ≥ 8`, there exists a unique `n`-mark chamber optimum whose
    total length `L = P(n - 1)` is strictly fractional (`L ∉ ℤ`, with exact reduced denominator `3`). -/
theorem cor1_2_all_n_ge_8 :
    ∀ n, 8 ≤ n → ∃ P : Nat → Q, UniqueChamberOpt n P ∧ qHasExactDen (P (n - 1)) 3 ∧ ¬ qIsInt (P (n - 1)) := by
  intro n hn
  let k := n - 8
  have hnk : 8 + k = n := by omega
  let P := iterDouble 8 (certP8q3.marksQ (by decide)) k
  have hU : UniqueChamberOpt n P := by
    have h := thm1_iter_uniqueOpt (by omega : 2 ≤ 8) p8_q3_uniqueOpt k
    rwa [hnk] at h
  have hden : ∀ j, qHasExactDen (iterDouble 8 (certP8q3.marksQ (by decide)) j (8 + j - 1)) 3 := by
    intro j
    induction j with
    | zero =>
        refine ⟨154, by omega, by decide, ?_⟩
        unfold iterDouble FixedCert.marksQ certP8q3 qEq; rfl
    | succ j ih =>
        rw [iterDouble_len_step (by omega : 2 ≤ 8) j]
        exact qHasExactDen_double_odd (by decide : 3 % 2 = 1) ih
  have hden_n : qHasExactDen (P (n - 1)) 3 := by
    have h := hden k
    dsimp only [P]; rwa [hnk] at h
  exact ⟨P, hU, hden_n, qHasExactDen_not_int hden_n (by omega)⟩

/-- Helper: exact length of `iterDouble r OGR_4` is `7 * 2^r - 1`. -/
theorem iterDouble_ogr4_len :
    ∀ r, qEq (iterDouble 4 (certOGR4.marksQ (by decide)) r (4 + r - 1))
             (qOfInt (((7 * 2 ^ r - 1 : Nat) : Int))) := by
  intro r
  induction r with
  | zero =>
      unfold iterDouble FixedCert.marksQ certOGR4 qEq qOfInt; rfl
  | succ r ih =>
      rw [iterDouble_len_step (by omega : 2 ≤ 4) r]
      have h2 : qEq (qMul (qOfInt 2) (iterDouble 4 (certOGR4.marksQ (by decide)) r (4 + r - 1)))
                    (qOfInt (2 * ((7 * 2 ^ r - 1 : Nat) : Int))) := by
        refine qEq_trans (qEq_mul (qEq_refl _) ih) ?_; unfold qEq qMul qOfInt; simp
      refine qEq_trans (qEq_add h2 (qEq_refl qOne)) ?_
      unfold qEq qAdd qOfInt qOne; simp only [Int.natCast_one, Int.mul_one]
      have hp : 1 ≤ 2 ^ r := Nat.one_le_pow r 2 (by omega)
      have hpow : 2 ^ (r + 1) = 2 * 2 ^ r := by rw [Nat.pow_succ, Nat.mul_comm]
      omega

/-- Helper: one gluing step with `B11_7` starting from a unique chamber optimum with
    exact length `a / 7^k` (`a % 7 ≠ 0` when `k > 0`, or `a % 7 = 6` when `k = 0`) and `L ≥ 6`. -/
theorem b11_7_step {n k : Nat} {R : Nat → Q} {a : Int}
    (hn : 2 ≤ n) (hR : UniqueChamberOpt n R)
    (hL_eq : qEq (R (n - 1)) ⟨a, 7 ^ k, Nat.pow_pos (by omega)⟩)
    (hL_ge6 : qLe (qOfInt 6) (R (n - 1)))
    (hmod : (k = 0 → a % 7 = 6) ∧ (0 < k → a % 7 ≠ 0)) :
    ∃ (G : Nat → Q) (a' : Int),
      UniqueChamberOpt (n + 11) G ∧
      qEq (G (n + 11 - 1)) ⟨a', 7 ^ (k + 1), Nat.pow_pos (by omega)⟩ ∧
      qLe (qOfInt 6) (G (n + 11 - 1)) ∧
      a' % 7 ≠ 0 := by
  obtain ⟨hD, hsDen, amp, hsMin, hy0, hc0, _⟩ := BlockCert.sound certB11_7 certB11_7_valid
  have hL_min : qLe amp.sMin (R (n - 1)) := by
    refine qLe_trans ?_ hL_ge6
    rw [hsMin]; change (11 : Int) * 1 ≤ 6 * 2; omega
  have ⟨hG_opt, hG_len⟩ := lemma2_gluing_uniqueOpt amp hn hR hL_min
  let d : Nat := 7 ^ k
  have hd_pos : 0 < d := Nat.pow_pos (by omega)
  have hd1_pos : 0 < 7 ^ (k + 1) := Nat.pow_pos (by omega)
  let a' : Int := 297 * a + 883 * (d : Int)
  have hlen_exact : qEq (glueRuler n R (amp.block (R (n - 1))) (amp.block (R (n - 1)) (11 - 1)) (n + 11 - 1))
                        ⟨a', 7 ^ (k + 1), hd1_pos⟩ := by
    refine qEq_trans hG_len ?_
    rw [hy0, hc0]
    have h2y : qEq (qAdd qOne (qMul (qOfInt 2) ⟨certB11_7.u.getD 0 0, certB11_7.D, hD⟩)) ⟨297, 7, by omega⟩ := by
      change (1 * ((1 * 7 : Nat) : Int) + 2 * 145 * ((1 : Nat) : Int)) * ((7 : Nat) : Int) = 297 * ((1 * (1 * 7) : Nat) : Int); omega
    have h2c : qEq (qAdd (qMul (qOfInt 2) ⟨certB11_7.m0.getD (certB11_7.n - 1) 0, certB11_7.D, hD⟩) qOne) ⟨883, 7, by omega⟩ := by
      change (2 * 438 * ((1 : Nat) : Int) + 1 * ((1 * 7 : Nat) : Int)) * ((7 : Nat) : Int) = 883 * ((1 * 7 * 1 : Nat) : Int); omega
    have hmul : qEq (qMul (qAdd qOne (qMul (qOfInt 2) ⟨certB11_7.u.getD 0 0, certB11_7.D, hD⟩)) (R (n - 1)))
                    ⟨297 * a, 7 * d, Nat.mul_pos (by omega) hd_pos⟩ := by
      refine qEq_trans (qEq_mul h2y hL_eq) ?_; unfold qEq qMul; rfl
    have hc_scaled : qEq (qAdd (qMul (qOfInt 2) ⟨certB11_7.m0.getD (certB11_7.n - 1) 0, certB11_7.D, hD⟩) qOne)
                         ⟨883 * (d : Int), 7 * d, Nat.mul_pos (by omega) hd_pos⟩ := by
      refine qEq_trans h2c ?_; unfold qEq; simp only [Int.natCast_mul]; rw [Int.mul_assoc, Int.mul_comm ((7 : Nat) : Int) (d : Int)]
    refine qEq_trans (qEq_trans (qEq_add hmul hc_scaled) qAdd_same_den) ?_
    unfold qEq; simp only [a', d, Nat.pow_succ, Nat.mul_comm (7 ^ k) 7]
  have hge6 : qLe (qOfInt 6) (glueRuler n R (amp.block (R (n - 1))) (amp.block (R (n - 1)) (11 - 1)) (n + 11 - 1)) := by
    have ha_ge : 6 * (d : Int) ≤ a := by
      have := qEq_congr_qLe (qEq_refl _) hL_eq hL_ge6
      unfold qLe qOfInt at this; simp only [Int.natCast_one, Int.mul_one] at this; exact this
    refine qEq_congr_qLe (qEq_refl _) (qEq_symm hlen_exact) ?_
    unfold qLe qOfInt; simp only [a', d, Nat.pow_succ, Int.natCast_mul, Int.natCast_one, Int.mul_one]
    omega
  have ha'_mod : a' % 7 ≠ 0 := by
    dsimp only [a', d]
    cases k with
    | zero =>
        have h6 := hmod.1 rfl
        simp only [Nat.pow_zero, Int.natCast_one, Int.mul_one]
        omega
    | succ k' =>
        have hnz := hmod.2 (by omega)
        have h7d : ((7 ^ (k' + 1) : Nat) : Int) % 7 = 0 :=
          int_emod_zero_of_nat_dvd (by rw [Nat.pow_succ]; exact Nat.dvd_mul_left 7 (7 ^ k'))
        omega
  exact ⟨glueRuler n R (amp.block (R (n - 1))) (amp.block (R (n - 1)) (11 - 1)), a', hG_opt, hlen_exact, hge6, ha'_mod⟩

/-- Theorem 2 (Part 1 — Exponential Denominator Growth): For EVERY `n ≥ 4`, there exists an
    `n`-mark real Golomb ruler `P` that is the unique optimum of its chamber and whose total
    length `L = P(n - 1)` has EXACT reduced denominator `7 ^ ((n - 4) / 11)`! -/
theorem thm2_exp_denom_7 :
    ∀ n, 4 ≤ n → ∃ P : Nat → Q, UniqueChamberOpt n P ∧ qHasExactDen (P (n - 1)) (7 ^ ((n - 4) / 11)) := by
  intro n hn
  let r := (n - 4) % 11
  let q := (n - 4) / 11
  have hnrq : 4 + r + 11 * q = n := by omega
  have hchain : ∀ k, ∃ (P : Nat → Q) (a : Int),
      UniqueChamberOpt (4 + r + 11 * k) P ∧
      qEq (P (4 + r + 11 * k - 1)) ⟨a, 7 ^ k, Nat.pow_pos (by omega)⟩ ∧
      qLe (qOfInt 6) (P (4 + r + 11 * k - 1)) ∧
      ((k = 0 → a % 7 = 6) ∧ (0 < k → a % 7 ≠ 0)) := by
    intro k
    induction k with
    | zero =>
        let R0 := iterDouble 4 (certOGR4.marksQ (by decide)) r
        have hU0 : UniqueChamberOpt (4 + r) R0 := thm1_iter_uniqueOpt (by omega : 2 ≤ 4) ogr4_uniqueOpt r
        have hL0 := iterDouble_ogr4_len r
        have hp : 1 ≤ 2 ^ r := Nat.one_le_pow r 2 (by omega)
        refine ⟨R0, ((7 * 2 ^ r - 1 : Nat) : Int), by simpa using hU0, ?_, ?_, ?_, ?_⟩
        · simpa [R0, qOfInt] using hL0
        · refine qEq_congr_qLe (qEq_refl _) (qEq_symm (by simpa [R0, qOfInt] using hL0)) ?_
          unfold qLe qOfInt; simp only [Int.natCast_one, Int.mul_one]; omega
        · intro _; omega
        · intro h0; omega
    | succ k ih =>
        obtain ⟨R, a, hU, hLeq, hL6, hmod⟩ := ih
        obtain ⟨G, a', hUG, hLG, hG6, ha'⟩ := b11_7_step (by omega : 2 ≤ 4 + r + 11 * k) hU hLeq hL6 hmod
        have hidx : 4 + r + 11 * k + 11 = 4 + r + 11 * (k + 1) := by omega
        rw [hidx] at hUG hLG hG6
        exact ⟨G, a', hUG, hLG, hG6, ⟨fun h => by omega, fun _ => ha'⟩⟩
  obtain ⟨P, a, hU, hLeq, _, hmod⟩ := hchain q
  rw [hnrq] at hU hLeq
  refine ⟨P, hU, a, Nat.pow_pos (by omega), ?_, hLeq⟩
  change Nat.gcd a.natAbs (7 ^ q) = 1
  cases hq0 : q with
  | zero => simp [Nat.pow_zero]
  | succ q' =>
      have hnz : a % 7 ≠ 0 := hmod.2 (by omega)
      exact smallPrime_coprime_pow isSmallPrime_7 (not_nat_dvd_natAbs_iff.mpr hnz) (q' + 1)

/-- Theorem 2 (Part 3 — Nathanson Lattice Dilation Lower Bound): For every `n ≥ 4`, there exists
    a unique `n`-mark chamber optimum `P` such that any lattice `(1/Δ)ℤ` containing all marks of `P`
    must satisfy `7 ^ ((n - 4) / 11) ∣ Δ` and `7 ^ ((n - 4) / 11) ≤ Δ`. -/
theorem thm2_nathanson_dilation_bound :
    ∀ n, 4 ≤ n → ∃ P : Nat → Q, UniqueChamberOpt n P ∧
      ∀ Δ : Nat, 0 < Δ → (∀ i, i < n → qIsInt (qMul (qOfInt Δ) (P i))) →
        7 ^ ((n - 4) / 11) ∣ Δ ∧ 7 ^ ((n - 4) / 11) ≤ Δ := by
  intro n hn
  obtain ⟨P, hU, hden⟩ := thm2_exp_denom_7 n hn
  refine ⟨P, hU, ?_⟩
  intro Δ hΔ hall
  have hdvd := qHasExactDen_dvd_of_mul_int hden hΔ (hall (n - 1) (by omega))
  exact ⟨hdvd, Nat.le_of_dvd hΔ hdvd⟩

/-- Helper: general single gluing step for Theorem 2(2) smooth denominator construction.
    Given an `AmplifierSpec` whose affine length map is `(A*L + B) / q`,
    gluing onto `R` with `L(R) = a / D ≥ 8` produces `L(G) = (A*a + B*D) / (q*D) ≥ 8`. -/
theorem smooth_glue_step {nB q : Nat} (amp : AmplifierSpec nB)
    {A B : Int} (hq : 0 < q)
    (hsMin : qLe amp.sMin (qOfInt 8))
    (h2y : qEq (qAdd qOne (qMul (qOfInt 2) amp.y0)) ⟨A, q, hq⟩)
    (h2c : qEq (qAdd (qMul (qOfInt 2) amp.c0) qOne) ⟨B, q, hq⟩)
    (hAB : 8 * (q : Int) ≤ 8 * A + B) (hA_nn : 0 ≤ A)
    {n D : Nat} {R : Nat → Q} {a : Int}
    (hn : 2 ≤ n) (hD : 0 < D) (hR : UniqueChamberOpt n R)
    (hLeq : qEq (R (n - 1)) ⟨a, D, hD⟩) (hL8 : qLe (qOfInt 8) (R (n - 1))) :
    ∃ G : Nat → Q,
      UniqueChamberOpt (n + nB) G ∧
      qEq (G (n + nB - 1)) ⟨A * a + B * (D : Int), q * D, Nat.mul_pos hq hD⟩ ∧
      qLe (qOfInt 8) (G (n + nB - 1)) := by
  have ⟨hUG, hLG⟩ := lemma2_gluing_uniqueOpt amp hn hR (qLe_trans hsMin hL8)
  let G := glueRuler n R (amp.block (R (n - 1))) (amp.block (R (n - 1)) (nB - 1))
  have hG_exact : qEq (G (n + nB - 1)) ⟨A * a + B * (D : Int), q * D, Nat.mul_pos hq hD⟩ := by
    refine qEq_trans hLG ?_
    have hmul : qEq (qMul (qAdd qOne (qMul (qOfInt 2) amp.y0)) (R (n - 1)))
                    ⟨A * a, q * D, Nat.mul_pos hq hD⟩ := by
      refine qEq_trans (qEq_mul h2y hLeq) ?_; unfold qEq qMul; simp
    have hadd : qEq (qAdd (qMul (qOfInt 2) amp.c0) qOne)
                    ⟨B * (D : Int), q * D, Nat.mul_pos hq hD⟩ := by
      refine qEq_trans h2c ?_; unfold qEq; simp only [Int.natCast_mul]; rw [Int.mul_assoc, Int.mul_comm (q : Int) (D : Int)]
    exact qEq_trans (qEq_add hmul hadd) qAdd_same_den
  have hG8 : qLe (qOfInt 8) (G (n + nB - 1)) := by
    have ha8 : 8 * (D : Int) ≤ a := by
      have := qEq_congr_qLe (qEq_refl _) hLeq hL8
      unfold qLe qOfInt at this; simp only [Int.natCast_one, Int.mul_one] at this; exact this
    have hmulA : A * (8 * (D : Int)) ≤ A * a := Int.mul_le_mul_of_nonneg_left ha8 hA_nn
    have hmulD : (8 * (q : Int)) * (D : Int) ≤ (8 * A + B) * (D : Int) :=
      Int.mul_le_mul_of_nonneg_right hAB (by omega)
    refine qEq_congr_qLe (qEq_refl _) (qEq_symm hG_exact) ?_
    unfold qLe qOfInt; simp only [Int.natCast_mul, Int.natCast_one, Int.mul_one]
    rw [Int.add_mul] at hmulD
    have e1 : A * (8 * (D : Int)) = 8 * A * (D : Int) := by rw [Int.mul_left_comm, Int.mul_assoc]
    have e2 : 8 * ((q : Int) * (D : Int)) = 8 * (q : Int) * (D : Int) := (Int.mul_assoc _ _ _).symm
    omega
  exact ⟨G, hUG, hG_exact, hG8⟩

/-- Helper: one doubling step preserves `L ≥ 8` and replaces `a / D` by `(2*a + D) / D`. -/
theorem smooth_double_step {n D : Nat} {R : Nat → Q} {a : Int}
    (hn : 2 ≤ n) (hD : 0 < D) (hR : UniqueChamberOpt n R)
    (hLeq : qEq (R (n - 1)) ⟨a, D, hD⟩) (hL8 : qLe (qOfInt 8) (R (n - 1))) :
    ∃ G : Nat → Q,
      UniqueChamberOpt (n + 1) G ∧
      qEq (G (n + 1 - 1)) ⟨2 * a + (D : Int), D, hD⟩ ∧
      qLe (qOfInt 8) (G (n + 1 - 1)) := by
  let G := doubleRuler n R
  have hUG : UniqueChamberOpt (n + 1) G := thm1_doubling_uniqueOpt hn hR
  have hG_exact : qEq (G (n + 1 - 1)) ⟨2 * a + (D : Int), D, hD⟩ := by
    have h1 : n + 1 - 1 = n := by omega
    have h2 : ¬ (n < n) := by omega
    dsimp only [G]; rw [h1]; unfold doubleRuler; simp only [h2, ↓reduceIte]
    have hm : qEq (qMul (qOfInt 2) (R (n - 1))) ⟨2 * a, D, hD⟩ := by
      refine qEq_trans (qEq_mul (qEq_refl _) hLeq) ?_; unfold qEq qMul qOfInt; simp
    exact qEq_trans (qEq_add hm (qOne_same_den hD)) qAdd_same_den
  have hG8 : qLe (qOfInt 8) (G (n + 1 - 1)) := by
    have ha8 : 8 * (D : Int) ≤ a := by
      have := qEq_congr_qLe (qEq_refl _) hLeq hL8
      unfold qLe qOfInt at this; simp only [Int.natCast_one, Int.mul_one] at this; exact this
    refine qEq_congr_qLe (qEq_refl _) (qEq_symm hG_exact) ?_
    unfold qLe qOfInt; simp only [Int.natCast_one, Int.mul_one]; omega
  exact ⟨G, hUG, hG_exact, hG8⟩

/-- Stage 1 (`B8_3`, `L' = (95*L + 219)/3`): build `D = 3^b` starting from `OGR_5` (`L = 11 ≥ 8`). -/
theorem smooth_stage1_B8_3 (b : Nat) :
    ∃ n : Nat, ∃ (P : Nat → Q) (num : Int),
      5 ≤ n ∧ UniqueChamberOpt n P ∧
      qEq (P (n - 1)) ⟨num, 3 ^ b, Nat.pow_pos (by omega)⟩ ∧
      qLe (qOfInt 8) (P (n - 1)) ∧
      (0 < b → num % 3 ≠ 0) := by
  obtain ⟨hD3, _, amp3, hs3, hy3, hc3, _⟩ := BlockCert.sound certB8_3 certB8_3_valid
  have hsMin3 : qLe amp3.sMin (qOfInt 8) := by rw [hs3]; change (3 : Int) * 1 ≤ 8 * 1; omega
  have h2y3 : qEq (qAdd qOne (qMul (qOfInt 2) amp3.y0)) ⟨95, 3, by omega⟩ := by
    rw [hy3]; change (1 * ((1 * 3 : Nat) : Int) + 2 * 46 * ((1 : Nat) : Int)) * ((3 : Nat) : Int) = 95 * ((1 * (1 * 3) : Nat) : Int); omega
  have h2c3 : qEq (qAdd (qMul (qOfInt 2) amp3.c0) qOne) ⟨219, 3, by omega⟩ := by
    rw [hc3]; change (2 * 108 * ((1 : Nat) : Int) + 1 * ((1 * 3 : Nat) : Int)) * ((3 : Nat) : Int) = 219 * ((1 * 3 * 1 : Nat) : Int); omega
  induction b with
  | zero =>
      refine ⟨5, certOGR5.marksQ (by decide), 11, by omega, ogr5_uniqueOpt, ?_, ?_, fun h => by omega⟩
      · unfold FixedCert.marksQ certOGR5 qEq; rfl
      · unfold FixedCert.marksQ certOGR5 qLe qOfInt; decide
  | succ k ih =>
      obtain ⟨n, R, num, hn5, hUR, hLR, hR8, hmod3⟩ := ih
      have hprep : ∃ n0 : Nat, ∃ (R0 : Nat → Q) (num0 : Int),
          5 ≤ n0 ∧ UniqueChamberOpt n0 R0 ∧
          qEq (R0 (n0 - 1)) ⟨num0, 3 ^ k, Nat.pow_pos (by omega)⟩ ∧
          qLe (qOfInt 8) (R0 (n0 - 1)) ∧ num0 % 3 ≠ 0 := by
        by_cases hnz : num % 3 ≠ 0
        · exact ⟨n, R, num, hn5, hUR, hLR, hR8, hnz⟩
        · have hk0 : k = 0 := by cases k with | zero => rfl | succ k' => exact (hmod3 (by omega) (by omega)).elim
          subst hk0
          obtain ⟨G, hUG, hLG, hG8⟩ := smooth_double_step (by omega) (Nat.pow_pos (by omega)) hUR hLR hR8
          refine ⟨n + 1, G, 2 * num + ((3 ^ 0 : Nat) : Int), by omega, hUG, hLG, hG8, ?_⟩
          simp only [Nat.pow_zero, Int.natCast_one]; omega
      obtain ⟨n0, R0, num0, hn0, hUR0, hLR0, hR80, hnum0_3⟩ := hprep
      obtain ⟨G, hUG, hLG, hG8⟩ :=
        smooth_glue_step amp3 (by omega : 0 < 3) hsMin3 h2y3 h2c3 (by omega) (by omega)
          (by omega) (Nat.pow_pos (by omega)) hUR0 hLR0 hR80
      have hpow : 3 * 3 ^ k = 3 ^ (k + 1) := by rw [Nat.pow_succ, Nat.mul_comm]
      refine ⟨n0 + 8, G, 95 * num0 + 219 * ((3 ^ k : Nat) : Int), by omega, hUG, ?_, hG8, ?_⟩
      · refine qEq_trans hLG ?_; unfold qEq; simp only [hpow]
      · intro _; omega

/-- Stage 2 (`B13_5`, `L' = (323*L + 1045)/5`): build `D = 3^b * 5^c`. -/
theorem smooth_stage2_B13_5 (b c : Nat) :
    ∃ n : Nat, ∃ (P : Nat → Q) (num : Int),
      5 ≤ n ∧ UniqueChamberOpt n P ∧
      qEq (P (n - 1)) ⟨num, 3 ^ b * 5 ^ c, Nat.mul_pos (Nat.pow_pos (by omega)) (Nat.pow_pos (by omega))⟩ ∧
      qLe (qOfInt 8) (P (n - 1)) ∧
      (0 < b → num % 3 ≠ 0) ∧ (0 < c → num % 5 ≠ 0) := by
  obtain ⟨hD5, _, amp5, hs5, hy5, hc5, _⟩ := BlockCert.sound certB13_5 certB13_5_valid
  have hsMin5 : qLe amp5.sMin (qOfInt 8) := by rw [hs5]; change (5 : Int) * 1 ≤ 8 * 2; omega
  have h2y5 : qEq (qAdd qOne (qMul (qOfInt 2) amp5.y0)) ⟨323, 5, by omega⟩ := by
    rw [hy5]; change (1 * ((1 * 5 : Nat) : Int) + 2 * 159 * ((1 : Nat) : Int)) * ((5 : Nat) : Int) = 323 * ((1 * (1 * 5) : Nat) : Int); omega
  have h2c5 : qEq (qAdd (qMul (qOfInt 2) amp5.c0) qOne) ⟨1045, 5, by omega⟩ := by
    rw [hc5]; change (2 * 520 * ((1 : Nat) : Int) + 1 * ((1 * 5 : Nat) : Int)) * ((5 : Nat) : Int) = 1045 * ((1 * 5 * 1 : Nat) : Int); omega
  induction c with
  | zero =>
      obtain ⟨n, P, num, hn5, hUP, hLP, hP8, hmod3⟩ := smooth_stage1_B8_3 b
      refine ⟨n, P, num, hn5, hUP, ?_, hP8, hmod3, fun h => by omega⟩
      refine qEq_trans hLP ?_; unfold qEq; simp
  | succ k ih =>
      obtain ⟨n, R, num, hn5, hUR, hLR, hR8, hmod3, hmod5⟩ := ih
      let Dk := 3 ^ b * 5 ^ k
      have hDk : 0 < Dk := Nat.mul_pos (Nat.pow_pos (by omega)) (Nat.pow_pos (by omega))
      have hDk_mod3 : 0 < b → (Dk : Int) % 3 = 0 := by
        intro hb; apply int_emod_zero_of_nat_dvd
        dsimp only [Dk]
        cases b with | zero => omega | succ b' => rw [Nat.pow_succ]; exact nat_dvd_mul_left (Nat.dvd_mul_left 3 _)
      have hprep : ∃ n0 : Nat, ∃ (R0 : Nat → Q) (num0 : Int),
          5 ≤ n0 ∧ UniqueChamberOpt n0 R0 ∧
          qEq (R0 (n0 - 1)) ⟨num0, Dk, hDk⟩ ∧ qLe (qOfInt 8) (R0 (n0 - 1)) ∧
          (0 < b → num0 % 3 ≠ 0) ∧ num0 % 5 ≠ 0 := by
        by_cases hnz : num % 5 ≠ 0
        · exact ⟨n, R, num, hn5, hUR, hLR, hR8, hmod3, hnz⟩
        · have hk0 : k = 0 := by cases k with | zero => rfl | succ k' => exact (hmod5 (by omega) (by omega)).elim
          obtain ⟨G, hUG, hLG, hG8⟩ := smooth_double_step (by omega) hDk hUR hLR hR8
          have hDk5 : (Dk : Int) % 5 ≠ 0 := by
            dsimp only [Dk]; rw [hk0, Nat.pow_zero, Nat.mul_one]
            exact int_emod_ne_zero_of_coprime (q := 5) (by omega) (coprime_pow_left (by decide) b)
          refine ⟨n + 1, G, 2 * num + (Dk : Int), by omega, hUG, hLG, hG8, ?_, ?_⟩
          · intro hb; have h3a := hmod3 hb; have h3D := hDk_mod3 hb; omega
          · omega
      obtain ⟨n0, R0, num0, hn0, hUR0, hLR0, hR80, hm3, hm5⟩ := hprep
      obtain ⟨G, hUG, hLG, hG8⟩ :=
        smooth_glue_step amp5 (by omega : 0 < 5) hsMin5 h2y5 h2c5 (by omega) (by omega)
          (by omega) hDk hUR0 hLR0 hR80
      have hpow : 5 * Dk = 3 ^ b * 5 ^ (k + 1) := by dsimp only [Dk]; rw [Nat.pow_succ, Nat.mul_left_comm, Nat.mul_comm 5 (5 ^ k)]
      refine ⟨n0 + 13, G, 323 * num0 + 1045 * (Dk : Int), by omega, hUG, ?_, hG8, ?_, ?_⟩
      · refine qEq_trans hLG ?_; unfold qEq; simp only [hpow]
      · intro hb; have h3a := hm3 hb; have h3D := hDk_mod3 hb; omega
      · intro _; omega

/-- Helper: if `7 ∣ (629*x + 2521*d)` and `7 ∤ d`, then `7 ∤ (629*(2*x + d) + 2521*d)`. -/
theorem mod7_double_breaks {x d : Int} (h0 : (629 * x + 2521 * d) % 7 = 0) (hd : d % 7 ≠ 0) :
    (629 * (2 * x + d) + 2521 * d) % 7 ≠ 0 := by
  rcases Int.dvd_of_emod_eq_zero h0 with ⟨t, ht⟩
  have h1 : 629 * (2 * x + d) + 2521 * d = 7 * (2 * t - 270 * d) - 2 * d := by omega
  rw [h1]
  have h2 : (7 * (2 * t - 270 * d)) % 7 = 0 := Int.emod_eq_zero_of_dvd ⟨2 * t - 270 * d, rfl⟩
  omega

/-- Stage 3 (`B15_7`, `L' = (629*L + 2521)/7`): build `D = 3^b * 5^c * 7^d`. -/
theorem smooth_stage3_B15_7 (b c d : Nat) :
    ∃ n : Nat, ∃ (P : Nat → Q) (num : Int),
      5 ≤ n ∧ UniqueChamberOpt n P ∧
      qEq (P (n - 1)) ⟨num, 3 ^ b * 5 ^ c * 7 ^ d,
        Nat.mul_pos (Nat.mul_pos (Nat.pow_pos (by omega)) (Nat.pow_pos (by omega))) (Nat.pow_pos (by omega))⟩ ∧
      qLe (qOfInt 8) (P (n - 1)) ∧
      (0 < b → num % 3 ≠ 0) ∧ (0 < c → num % 5 ≠ 0) ∧ (0 < d → num % 7 ≠ 0) := by
  obtain ⟨hD7, _, amp7, hs7, hy7, hc7, _⟩ := BlockCert.sound certB15_7 certB15_7_valid
  have hsMin7 : qLe amp7.sMin (qOfInt 8) := by rw [hs7]; change (8 : Int) * 1 ≤ 8 * 1; omega
  have h2y7 : qEq (qAdd qOne (qMul (qOfInt 2) amp7.y0)) ⟨629, 7, by omega⟩ := by
    rw [hy7]; change (1 * ((1 * 7 : Nat) : Int) + 2 * 311 * ((1 : Nat) : Int)) * ((7 : Nat) : Int) = 629 * ((1 * (1 * 7) : Nat) : Int); omega
  have h2c7 : qEq (qAdd (qMul (qOfInt 2) amp7.c0) qOne) ⟨2521, 7, by omega⟩ := by
    rw [hc7]; change (2 * 1257 * ((1 : Nat) : Int) + 1 * ((1 * 7 : Nat) : Int)) * ((7 : Nat) : Int) = 2521 * ((1 * 7 * 1 : Nat) : Int); omega
  induction d with
  | zero =>
      obtain ⟨n, P, num, hn5, hUP, hLP, hP8, hm3, hm5⟩ := smooth_stage2_B13_5 b c
      refine ⟨n, P, num, hn5, hUP, ?_, hP8, hm3, hm5, fun h => by omega⟩
      refine qEq_trans hLP ?_; unfold qEq; simp
  | succ k ih =>
      obtain ⟨n, R, num, hn5, hUR, hLR, hR8, hm3, hm5, hm7⟩ := ih
      let Dk := 3 ^ b * 5 ^ c * 7 ^ k
      have hDk : 0 < Dk := Nat.mul_pos (Nat.mul_pos (Nat.pow_pos (by omega)) (Nat.pow_pos (by omega))) (Nat.pow_pos (by omega))
      have hDk_mod3 : 0 < b → (Dk : Int) % 3 = 0 := by
        intro hb; apply int_emod_zero_of_nat_dvd
        dsimp only [Dk]
        cases b with | zero => omega | succ b' => rw [Nat.pow_succ]; exact nat_dvd_mul_left (nat_dvd_mul_left (Nat.dvd_mul_left 3 _))
      have hDk_mod5 : 0 < c → (Dk : Int) % 5 = 0 := by
        intro hc; apply int_emod_zero_of_nat_dvd
        dsimp only [Dk]
        cases c with | zero => omega | succ c' => rw [Nat.pow_succ]; exact nat_dvd_mul_left (nat_dvd_mul_right (Nat.dvd_mul_left 5 _))
      have hDk_mod7 : 0 < k → (Dk : Int) % 7 = 0 := by
        intro hk; apply int_emod_zero_of_nat_dvd
        dsimp only [Dk]
        cases k with | zero => omega | succ k' => rw [Nat.pow_succ]; exact nat_dvd_mul_right (Nat.dvd_mul_left 7 _)
      have hprep : ∃ n0 : Nat, ∃ (R0 : Nat → Q) (num0 : Int),
          5 ≤ n0 ∧ UniqueChamberOpt n0 R0 ∧
          qEq (R0 (n0 - 1)) ⟨num0, Dk, hDk⟩ ∧ qLe (qOfInt 8) (R0 (n0 - 1)) ∧
          (0 < b → num0 % 3 ≠ 0) ∧ (0 < c → num0 % 5 ≠ 0) ∧
          (629 * num0 + 2521 * (Dk : Int)) % 7 ≠ 0 := by
        by_cases hnz : (629 * num + 2521 * (Dk : Int)) % 7 ≠ 0
        · exact ⟨n, R, num, hn5, hUR, hLR, hR8, hm3, hm5, hnz⟩
        · have h7zero : (629 * num + 2521 * (Dk : Int)) % 7 = 0 := by
            by_cases hz : (629 * num + 2521 * (Dk : Int)) % 7 = 0; exact hz; exact (hnz hz).elim
          have hk0 : k = 0 := by
            cases k with
            | zero => rfl
            | succ k' =>
                have h7a := hm7 (by omega)
                have h7D := hDk_mod7 (by omega)
                omega
          have hDk7 : (Dk : Int) % 7 ≠ 0 := by
            dsimp only [Dk]; rw [hk0, Nat.pow_zero, Nat.mul_one]
            exact int_emod_ne_zero_of_coprime (q := 7) (by omega)
              ((coprime_pow_left (by decide) b).mul_left (coprime_pow_left (by decide) c))
          obtain ⟨G, hUG, hLG, hG8⟩ := smooth_double_step (by omega) hDk hUR hLR hR8
          refine ⟨n + 1, G, 2 * num + (Dk : Int), by omega, hUG, hLG, hG8, ?_, ?_, ?_⟩
          · intro hb; have h3a := hm3 hb; have h3D := hDk_mod3 hb; omega
          · intro hc; have h5a := hm5 hc; have h5D := hDk_mod5 hc; omega
          · exact mod7_double_breaks h7zero hDk7
      obtain ⟨n0, R0, num0, hn0, hUR0, hLR0, hR80, hm3', hm5', h7out⟩ := hprep
      obtain ⟨G, hUG, hLG, hG8⟩ :=
        smooth_glue_step amp7 (by omega : 0 < 7) hsMin7 h2y7 h2c7 (by omega) (by omega)
          (by omega) hDk hUR0 hLR0 hR80
      have hpow : 7 * Dk = 3 ^ b * 5 ^ c * 7 ^ (k + 1) := by
        dsimp only [Dk]; rw [Nat.pow_succ, Nat.mul_left_comm, Nat.mul_comm 7 (7 ^ k)]
      refine ⟨n0 + 15, G, 629 * num0 + 2521 * (Dk : Int), by omega, hUG, ?_, hG8, ?_, ?_, fun _ => h7out⟩
      · refine qEq_trans hLG ?_; unfold qEq; simp only [hpow]
      · intro hb; have h3a := hm3' hb; have h3D := hDk_mod3 hb; omega
      · intro hc; have h5a := hm5' hc; have h5D := hDk_mod5 hc; omega

/-- Stage 4 (`B13_2`, `L' = (191*L + 646)/2`): build `D = 2^a * 3^b * 5^c * 7^d`. -/
theorem smooth_stage4_B13_2 (a b c d : Nat) :
    ∃ n : Nat, ∃ (P : Nat → Q) (num : Int),
      5 ≤ n ∧ UniqueChamberOpt n P ∧
      qEq (P (n - 1)) ⟨num, 2 ^ a * 3 ^ b * 5 ^ c * 7 ^ d,
        Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.pow_pos (by omega)) (Nat.pow_pos (by omega))) (Nat.pow_pos (by omega))) (Nat.pow_pos (by omega))⟩ ∧
      qLe (qOfInt 8) (P (n - 1)) ∧
      (0 < a → num % 2 ≠ 0) ∧ (0 < b → num % 3 ≠ 0) ∧ (0 < c → num % 5 ≠ 0) ∧ (0 < d → num % 7 ≠ 0) := by
  obtain ⟨hD2, _, amp2, hs2, hy2, hc2, _⟩ := BlockCert.sound certB13_2 certB13_2_valid
  have hsMin2 : qLe amp2.sMin (qOfInt 8) := by rw [hs2]; change (2 : Int) * 1 ≤ 8 * 1; omega
  have h2y2 : qEq (qAdd qOne (qMul (qOfInt 2) amp2.y0)) ⟨191, 2, by omega⟩ := by
    rw [hy2]; change (1 * ((1 * 4 : Nat) : Int) + 2 * 189 * ((1 : Nat) : Int)) * ((2 : Nat) : Int) = 191 * ((1 * (1 * 4) : Nat) : Int); omega
  have h2c2 : qEq (qAdd (qMul (qOfInt 2) amp2.c0) qOne) ⟨646, 2, by omega⟩ := by
    rw [hc2]; change (2 * 644 * ((1 : Nat) : Int) + 1 * ((1 * 4 : Nat) : Int)) * ((2 : Nat) : Int) = 646 * ((1 * 4 * 1 : Nat) : Int); omega
  induction a with
  | zero =>
      obtain ⟨n, P, num, hn5, hUP, hLP, hP8, hm3, hm5, hm7⟩ := smooth_stage3_B15_7 b c d
      refine ⟨n, P, num, hn5, hUP, ?_, hP8, fun h => by omega, hm3, hm5, hm7⟩
      refine qEq_trans hLP ?_; unfold qEq; simp
  | succ k ih =>
      obtain ⟨n, R, num, hn5, hUR, hLR, hR8, hm2, hm3, hm5, hm7⟩ := ih
      let Dk := 2 ^ k * 3 ^ b * 5 ^ c * 7 ^ d
      have hDk : 0 < Dk := Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.pow_pos (by omega)) (Nat.pow_pos (by omega))) (Nat.pow_pos (by omega))) (Nat.pow_pos (by omega))
      have hDk_mod3 : 0 < b → (Dk : Int) % 3 = 0 := by
        intro hb; apply int_emod_zero_of_nat_dvd; dsimp only [Dk]
        cases b with | zero => omega | succ b' => rw [Nat.pow_succ]; exact nat_dvd_mul_left (nat_dvd_mul_left (nat_dvd_mul_right (Nat.dvd_mul_left 3 _)))
      have hDk_mod5 : 0 < c → (Dk : Int) % 5 = 0 := by
        intro hc; apply int_emod_zero_of_nat_dvd; dsimp only [Dk]
        cases c with | zero => omega | succ c' => rw [Nat.pow_succ]; exact nat_dvd_mul_left (nat_dvd_mul_right (Nat.dvd_mul_left 5 _))
      have hDk_mod7 : 0 < d → (Dk : Int) % 7 = 0 := by
        intro hd; apply int_emod_zero_of_nat_dvd; dsimp only [Dk]
        cases d with | zero => omega | succ d' => rw [Nat.pow_succ]; exact nat_dvd_mul_right (Nat.dvd_mul_left 7 _)
      have hprep : ∃ n0 : Nat, ∃ (R0 : Nat → Q) (num0 : Int),
          5 ≤ n0 ∧ UniqueChamberOpt n0 R0 ∧
          qEq (R0 (n0 - 1)) ⟨num0, Dk, hDk⟩ ∧ qLe (qOfInt 8) (R0 (n0 - 1)) ∧
          num0 % 2 ≠ 0 ∧ (0 < b → num0 % 3 ≠ 0) ∧ (0 < c → num0 % 5 ≠ 0) ∧ (0 < d → num0 % 7 ≠ 0) := by
        by_cases hnz : num % 2 ≠ 0
        · exact ⟨n, R, num, hn5, hUR, hLR, hR8, hnz, hm3, hm5, hm7⟩
        · have hk0 : k = 0 := by cases k with | zero => rfl | succ k' => exact (hm2 (by omega) (by omega)).elim
          have hDk2 : (Dk : Int) % 2 ≠ 0 := by
            dsimp only [Dk]; rw [hk0, Nat.pow_zero, Nat.one_mul]
            exact int_emod_ne_zero_of_coprime (q := 2) (by omega)
              (((coprime_pow_left (by decide) b).mul_left (coprime_pow_left (by decide) c)).mul_left (coprime_pow_left (by decide) d))
          obtain ⟨G, hUG, hLG, hG8⟩ := smooth_double_step (by omega) hDk hUR hLR hR8
          refine ⟨n + 1, G, 2 * num + (Dk : Int), by omega, hUG, hLG, hG8, ?_, ?_, ?_, ?_⟩
          · omega
          · intro hb; have h3a := hm3 hb; have h3D := hDk_mod3 hb; omega
          · intro hc; have h5a := hm5 hc; have h5D := hDk_mod5 hc; omega
          · intro hd; have h7a := hm7 hd; have h7D := hDk_mod7 hd; omega
      obtain ⟨n0, R0, num0, hn0, hUR0, hLR0, hR80, hm2', hm3', hm5', hm7'⟩ := hprep
      obtain ⟨G, hUG, hLG, hG8⟩ :=
        smooth_glue_step amp2 (by omega : 0 < 2) hsMin2 h2y2 h2c2 (by omega) (by omega)
          (by omega) hDk hUR0 hLR0 hR80
      have hpow : 2 * Dk = 2 ^ (k + 1) * 3 ^ b * 5 ^ c * 7 ^ d := by
        dsimp only [Dk]; rw [Nat.pow_succ, Nat.mul_comm (2 ^ k) 2]; simp only [Nat.mul_assoc]
      refine ⟨n0 + 13, G, 191 * num0 + 646 * (Dk : Int), by omega, hUG, ?_, hG8, ?_, ?_, ?_, ?_⟩
      · refine qEq_trans hLG ?_; unfold qEq; simp only [hpow]
      · intro _; omega
      · intro hb; have h3a := hm3' hb; have h3D := hDk_mod3 hb; omega
      · intro hc; have h5a := hm5' hc; have h5D := hDk_mod5 hc; omega
      · intro hd; have h7a := hm7' hd; have h7D := hDk_mod7 hd; omega

/-- Theorem 2 (Part 2 — Simultaneous `2^a 3^b 5^c 7^d` Realizability):
    For EVERY quadruple `(a, b, c, d) ∈ ℕ⁴`, there exists `n ≥ 5` and a unique `n`-mark chamber
    optimum `P` whose total length `L = P(n - 1)` has EXACT reduced denominator `2^a * 3^b * 5^c * 7^d`! -/
theorem thm2_smooth_2357 :
    ∀ a b c d : Nat, ∃ n : Nat, ∃ P : Nat → Q,
      5 ≤ n ∧ UniqueChamberOpt n P ∧ qHasExactDen (P (n - 1)) (2 ^ a * 3 ^ b * 5 ^ c * 7 ^ d) := by
  intro a b c d
  obtain ⟨n, P, num, hn5, hUP, hLP, _, hm2, hm3, hm5, hm7⟩ := smooth_stage4_B13_2 a b c d
  refine ⟨n, P, hn5, hUP, num,
    Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.pow_pos (by omega)) (Nat.pow_pos (by omega))) (Nat.pow_pos (by omega))) (Nat.pow_pos (by omega)),
    coprime_smooth_2357 hm2 hm3 hm5 hm7, hLP⟩

/-- Theorem 3 (Concrete Quadratic-Length Non-Integral Family):
    For EVERY odd prime `p ≥ 53`, gluing `P_8^(3)` onto the Erdős–Turán ruler `E_p` gives a
    valid `(8 + p)`-mark chamber `C(G)` such that EVERY optimal vertex `y` on `C(G)` is strictly
    non-integral (`y 1 = 7/3 ∉ ℤ`) and has quadratic total length
    `y(7 + p) ≤ 154/3 + 4*p^2 - 4*p + 3` (`< 4*p^2 + 55`). -/
theorem thm3_erdos_turan_p8q3_nonint {p : Nat} (hp : IsOddPrime p) (hp53 : 53 ≤ p) :
    ∃ G : Nat → Q, IsRuler (8 + p) G ∧
      (∃ yMin, InChamber (8 + p) G yMin ∧
        (∀ w, InChamber (8 + p) G w → qLe (yMin (8 + p - 1)) (w (8 + p - 1))) ∧
        (¬ qIsInt (yMin 1)) ∧
        qLe (yMin (8 + p - 1)) (qAdd (certP8q3.marksQ (by decide) 7) (qOfInt (2 * ((2 * p * p - 2 * p + 1 : Nat) : Int) + 1)))) ∧
      (∀ y, InChamber (8 + p) G y →
        (∀ w, InChamber (8 + p) G w → qLe (y (8 + p - 1)) (w (8 + p - 1))) →
        (¬ qIsInt (y 1)) ∧
        qLe (y (8 + p - 1)) (qAdd (certP8q3.marksQ (by decide) 7) (qOfInt (2 * ((2 * p * p - 2 * p + 1 : Nat) : Int) + 1)))) := by
  have hAp : qLe (certP8q3.marksQ (by decide) (8 - 1)) (qOfInt p) := by
    change (154 : Int) * 1 ≤ (p : Int) * 3
    omega
  let B : Nat → Q := fun k => qOfInt (erdosTuranNat p k)
  let G := glueRuler 8 (certP8q3.marksQ (by decide)) B (B (p - 1))
  have ⟨hGr, ⟨yMin, hyMin_in, hyMin_opt⟩, hdec⟩ := thm3_erdos_turan_decoupling (by omega : 2 ≤ 8) p8_q3_uniqueOpt hp hAp
  have hprop : ∀ y, InChamber (8 + p) G y →
      (∀ w, InChamber (8 + p) G w → qLe (y (8 + p - 1)) (w (8 + p - 1))) →
      (¬ qIsInt (y 1)) ∧
      qLe (y (8 + p - 1)) (qAdd (certP8q3.marksQ (by decide) 7) (qOfInt (2 * ((2 * p * p - 2 * p + 1 : Nat) : Int) + 1))) := by
    intro y hy hopt
    have ⟨hpref, hlen⟩ := hdec y hy hopt
    refine ⟨?_, hlen⟩
    intro hint
    have h1 : (3 : Int) ∣ 7 := (qIsInt_iff_dvd (certP8q3.marksQ (by decide) 1)).mp (qIsInt_congr (hpref 1 (by omega)) hint)
    rcases h1 with ⟨m, hm⟩
    omega
  exact ⟨G, hGr, ⟨yMin, hyMin_in, hyMin_opt, hprop yMin hyMin_in hyMin_opt⟩, hprop⟩

end RealGolombChamberGeometry
