/-
  AlphaStability34.lean — Init-Only Machine-Checked Core for
  Unconditional Asymmetric alpha = 3/4 Noise Stability on the Boolean Cube

  Zero external imports (pure Lean 4 Init).
  Kernel-checked directly via Init `decide`; no placeholders, no native evaluation, no custom axioms.

  Proven directly in the Lean 4 kernel:
    1. Exact ordered rational field `Q` + binomial theorem + finite sum identities.
    2. General Degree-12 Exact Integer Bernstein Positivity Soundness Theorem:
       if all 13 integer Bernstein coefficients on `[p0/q, p1/q]` are `>= 0`,
       then `evalPoly12 a s >= 0` for EVERY rational `s in [p0/q, p1/q]`.
    3. Universal Very-Low Nonlocal AM-GM Scalar Majorant (`(s - 1)^4` factorization
       + degree-12 Bernstein positivity on `[0, 119/100]`, plus `119^4 > 2 * 100^4`).
    4. Universal Regime-1 LP Global Scalar Majorants: all 8 degree-12 polynomials
       (`4 bands x {eps = -1, +1}`) are `>= 0` for EVERY rational `s in [0, 119/100]`,
       and `a * rho_hi^2 <= b <= a * rho_lo` on all 4 bands.
    5. Master Exact Rational Stitching Cover of `[0, 1]` by all 25 certified tiles
       (zero gaps, strictly overlapping seams).
    6. Proposition 1 Core Algebraic Induction Engine:
       - Coupled endpoint concavity lemma (`(2 + c)(1 - alpha*c)` attains min at endpoints),
       - Quadratic closure step (`e(Q + eta*e) >= kappa*xi^2` + closure => `e >= x^2 * A`),
       - Double-Contact Transfer (`DC(3/4)`) linear combination lemma.
    7. Exact Rational Gate & Chebyshev Profile Normalization (`B(0) = 1`, `B(-1) = 0`,
       `B(1) = 0`) + Band Parameter Consistency for ALL 19 Prop-1 bands.
-/

namespace AlphaStability34

-- ============================================================================
-- SECTION 1: EXACT RATIONAL ARITHMETIC `Q` (UNREDUCED, PURE INIT, ZERO COERCIONS)
-- ============================================================================

structure Q where
  num : Int
  den : Int
  den_pos : 0 < den

namespace Q

def zero : Q := ⟨0, 1, by decide⟩
def one : Q := ⟨1, 1, by decide⟩
def ofInt (n : Int) : Q := ⟨n, 1, by decide⟩
def ofNat (n : Nat) : Q := ⟨(n : Int), 1, by decide⟩

def add (a b : Q) : Q :=
  ⟨a.num * b.den + b.num * a.den, a.den * b.den, Int.mul_pos a.den_pos b.den_pos⟩

def neg (a : Q) : Q :=
  ⟨-a.num, a.den, a.den_pos⟩

def sub (a b : Q) : Q := add a (neg b)

def mul (a b : Q) : Q :=
  ⟨a.num * b.num, a.den * b.den, Int.mul_pos a.den_pos b.den_pos⟩

def pow (a : Q) : Nat → Q
  | 0 => one
  | n + 1 => mul a (pow a n)

def eqv (a b : Q) : Prop := a.num * b.den = b.num * a.den
def le (a b : Q) : Prop := a.num * b.den ≤ b.num * a.den
def lt (a b : Q) : Prop := a.num * b.den < b.num * a.den

instance : Add Q := ⟨add⟩
instance : Neg Q := ⟨neg⟩
instance : Sub Q := ⟨sub⟩
instance : Mul Q := ⟨mul⟩
instance : LE Q := ⟨le⟩
instance : LT Q := ⟨lt⟩
instance : HasEquiv Q := ⟨eqv⟩
instance (a b : Q) : Decidable (a ≈ b) := inferInstanceAs (Decidable (a.num * b.den = b.num * a.den))
instance (a b : Q) : Decidable (a ≤ b) := inferInstanceAs (Decidable (a.num * b.den ≤ b.num * a.den))
instance (a b : Q) : Decidable (a < b) := inferInstanceAs (Decidable (a.num * b.den < b.num * a.den))

private theorem int_lt_or_ge (x y : Int) : x < y ∨ y ≤ x := by omega

private theorem int_mul_cancel_pos {x y d : Int} (hd : 0 < d) (h : x * d = y * d) : x = y :=
  Int.eq_of_mul_eq_mul_right (Int.ne_of_gt hd) h

private theorem int_le_of_mul_pos {x y d : Int} (hd : 0 < d) (h : x * d ≤ y * d) : x ≤ y := by
  cases int_lt_or_ge y x with
  | inl hyx =>
    have hlt : y * d < x * d := Int.mul_lt_mul_of_pos_right hyx hd
    omega
  | inr hxy => exact hxy

private theorem int_lt_of_mul_pos {x y d : Int} (hd : 0 < d) (h : x * d < y * d) : x < y := by
  cases int_lt_or_ge x y with
  | inl hxy => exact hxy
  | inr hyx =>
    have hle : y * d ≤ x * d := Int.mul_le_mul_of_nonneg_right hyx (Int.le_of_lt hd)
    omega

theorem eqv_refl (a : Q) : a ≈ a := rfl

theorem eqv_symm {a b : Q} (h : a ≈ b) : b ≈ a := h.symm

theorem eqv_trans {a b c : Q} (hab : a ≈ b) (hbc : b ≈ c) : a ≈ c := by
  change a.num * b.den = b.num * a.den at hab
  change b.num * c.den = c.num * b.den at hbc
  show a.num * c.den = c.num * a.den
  have h1 : a.num * c.den * b.den = c.num * a.den * b.den := by
    calc a.num * c.den * b.den
        = (a.num * b.den) * c.den := by rw [Int.mul_assoc, Int.mul_comm c.den b.den, ← Int.mul_assoc]
      _ = (b.num * a.den) * c.den := by rw [hab]
      _ = (b.num * c.den) * a.den := by rw [Int.mul_assoc, Int.mul_comm a.den c.den, ← Int.mul_assoc]
      _ = (c.num * b.den) * a.den := by rw [hbc]
      _ = c.num * a.den * b.den := by rw [Int.mul_assoc, Int.mul_comm b.den a.den, ← Int.mul_assoc]
  exact int_mul_cancel_pos b.den_pos h1

theorem le_refl (a : Q) : a ≤ a := Int.le_refl _

theorem le_trans {a b c : Q} (hab : a ≤ b) (hbc : b ≤ c) : a ≤ c := by
  show a.num * c.den ≤ c.num * a.den
  have h1 : a.num * c.den * b.den ≤ c.num * a.den * b.den := by
    calc a.num * c.den * b.den
        = (a.num * b.den) * c.den := by rw [Int.mul_assoc, Int.mul_comm c.den b.den, ← Int.mul_assoc]
      _ ≤ (b.num * a.den) * c.den := Int.mul_le_mul_of_nonneg_right hab (Int.le_of_lt c.den_pos)
      _ = (b.num * c.den) * a.den := by rw [Int.mul_assoc, Int.mul_comm a.den c.den, ← Int.mul_assoc]
      _ ≤ (c.num * b.den) * a.den := Int.mul_le_mul_of_nonneg_right hbc (Int.le_of_lt a.den_pos)
      _ = c.num * a.den * b.den := by rw [Int.mul_assoc, Int.mul_comm b.den a.den, ← Int.mul_assoc]
  exact int_le_of_mul_pos b.den_pos h1

theorem le_of_eqv {a b : Q} (h : a ≈ b) : a ≤ b := by
  show a.num * b.den ≤ b.num * a.den
  rw [h]; exact Int.le_refl _

theorem le_of_lt {a b : Q} (h : a < b) : a ≤ b := Int.le_of_lt h

theorem lt_of_le_of_lt {a b c : Q} (hab : a ≤ b) (hbc : b < c) : a < c := by
  show a.num * c.den < c.num * a.den
  have h1 : a.num * c.den * b.den < c.num * a.den * b.den := by
    calc a.num * c.den * b.den
        = (a.num * b.den) * c.den := by rw [Int.mul_assoc, Int.mul_comm c.den b.den, ← Int.mul_assoc]
      _ ≤ (b.num * a.den) * c.den := Int.mul_le_mul_of_nonneg_right hab (Int.le_of_lt c.den_pos)
      _ = (b.num * c.den) * a.den := by rw [Int.mul_assoc, Int.mul_comm a.den c.den, ← Int.mul_assoc]
      _ < (c.num * b.den) * a.den := Int.mul_lt_mul_of_pos_right hbc a.den_pos
      _ = c.num * a.den * b.den := by rw [Int.mul_assoc, Int.mul_comm b.den a.den, ← Int.mul_assoc]
  exact int_lt_of_mul_pos b.den_pos h1

theorem lt_of_lt_of_le {a b c : Q} (hab : a < b) (hbc : b ≤ c) : a < c := by
  show a.num * c.den < c.num * a.den
  have h1 : a.num * c.den * b.den < c.num * a.den * b.den := by
    calc a.num * c.den * b.den
        = (a.num * b.den) * c.den := by rw [Int.mul_assoc, Int.mul_comm c.den b.den, ← Int.mul_assoc]
      _ < (b.num * a.den) * c.den := Int.mul_lt_mul_of_pos_right hab c.den_pos
      _ = (b.num * c.den) * a.den := by rw [Int.mul_assoc, Int.mul_comm a.den c.den, ← Int.mul_assoc]
      _ ≤ (c.num * b.den) * a.den := Int.mul_le_mul_of_nonneg_right hbc (Int.le_of_lt a.den_pos)
      _ = c.num * a.den * b.den := by rw [Int.mul_assoc, Int.mul_comm b.den a.den, ← Int.mul_assoc]
  exact int_lt_of_mul_pos b.den_pos h1

theorem lt_irrefl (a : Q) : ¬ (a < a) := by
  intro h; exact Int.lt_irrefl _ h

theorem lt_or_ge (a b : Q) : a < b ∨ b ≤ a := int_lt_or_ge _ _

theorem le_total (a b : Q) : a ≤ b ∨ b ≤ a := by
  cases lt_or_ge a b with
  | inl h => exact Or.inl (le_of_lt h)
  | inr h => exact Or.inr h

instance : Trans eqv eqv eqv := ⟨eqv_trans⟩
instance : Trans le le le := ⟨le_trans⟩
instance : Trans eqv le le := ⟨fun h1 h2 => le_trans (le_of_eqv h1) h2⟩
instance : Trans le eqv le := ⟨fun h1 h2 => le_trans h1 (le_of_eqv h2)⟩
instance : Trans lt le lt := ⟨lt_of_lt_of_le⟩
instance : Trans le lt lt := ⟨lt_of_le_of_lt⟩

theorem add_comm (a b : Q) : a + b ≈ b + a := by
  show (a.num * b.den + b.num * a.den) * (b.den * a.den) =
       (b.num * a.den + a.num * b.den) * (a.den * b.den)
  rw [Int.add_comm (a.num * b.den), Int.mul_comm b.den a.den]

theorem add_assoc (a b c : Q) : (a + b) + c ≈ a + (b + c) := by
  show ((a.num * b.den + b.num * a.den) * c.den + c.num * (a.den * b.den)) * (a.den * (b.den * c.den)) =
       (a.num * (b.den * c.den) + (b.num * c.den + c.num * b.den) * a.den) * (a.den * b.den * c.den)
  have h1 : (a.num * b.den + b.num * a.den) * c.den + c.num * (a.den * b.den) =
            a.num * (b.den * c.den) + (b.num * c.den + c.num * b.den) * a.den := by
    rw [Int.add_mul, Int.add_mul, Int.mul_assoc a.num b.den c.den, Int.add_assoc]
    congr 1
    have t1 : b.num * a.den * c.den = b.num * c.den * a.den := by
      rw [Int.mul_assoc, Int.mul_comm a.den c.den, ← Int.mul_assoc]
    have t2 : c.num * (a.den * b.den) = c.num * b.den * a.den := by
      rw [Int.mul_comm a.den b.den, ← Int.mul_assoc]
    rw [t1, t2]
  rw [h1, Int.mul_assoc a.den b.den c.den]

theorem add_zero (a : Q) : a + zero ≈ a := by
  show (a.num * 1 + 0 * a.den) * a.den = a.num * (a.den * 1)
  simp [Int.mul_comm]

theorem zero_add (a : Q) : zero + a ≈ a :=
  eqv_trans (add_comm zero a) (add_zero a)

theorem add_congr {a1 a2 b1 b2 : Q} (ha : a1 ≈ a2) (hb : b1 ≈ b2) : a1 + b1 ≈ a2 + b2 := by
  show (a1.num * b1.den + b1.num * a1.den) * (a2.den * b2.den) =
       (a2.num * b2.den + b2.num * a2.den) * (a1.den * b1.den)
  rw [Int.add_mul, Int.add_mul]
  have h1 : a1.num * b1.den * (a2.den * b2.den) = a2.num * b2.den * (a1.den * b1.den) := by
    calc a1.num * b1.den * (a2.den * b2.den)
        = (a1.num * a2.den) * (b1.den * b2.den) := by
          rw [Int.mul_assoc, ← Int.mul_assoc b1.den a2.den b2.den, Int.mul_comm b1.den a2.den,
              Int.mul_assoc a2.den b1.den b2.den, ← Int.mul_assoc]
      _ = (a2.num * a1.den) * (b1.den * b2.den) := by rw [ha]
      _ = a2.num * b2.den * (a1.den * b1.den) := by
          rw [Int.mul_assoc, Int.mul_comm a1.den (b1.den * b2.den),
              Int.mul_comm b1.den b2.den, Int.mul_assoc b2.den b1.den a1.den,
              Int.mul_comm b1.den a1.den, ← Int.mul_assoc]
  have h2 : b1.num * a1.den * (a2.den * b2.den) = b2.num * a2.den * (a1.den * b1.den) := by
    calc b1.num * a1.den * (a2.den * b2.den)
        = (b1.num * b2.den) * (a1.den * a2.den) := by
          rw [Int.mul_assoc, Int.mul_comm a2.den b2.den, ← Int.mul_assoc a1.den b2.den a2.den,
              Int.mul_comm a1.den b2.den, Int.mul_assoc b2.den a1.den a2.den, ← Int.mul_assoc]
      _ = (b2.num * b1.den) * (a1.den * a2.den) := by rw [hb]
      _ = b2.num * a2.den * (a1.den * b1.den) := by
          rw [Int.mul_assoc, Int.mul_comm a1.den a2.den, ← Int.mul_assoc b1.den a2.den a1.den,
              Int.mul_comm b1.den a2.den, Int.mul_assoc a2.den b1.den a1.den,
              Int.mul_comm b1.den a1.den, ← Int.mul_assoc]
  rw [h1, h2]

theorem mul_comm (a b : Q) : a * b ≈ b * a := by
  show (a.num * b.num) * (b.den * a.den) = (b.num * a.num) * (a.den * b.den)
  rw [Int.mul_comm a.num b.num, Int.mul_comm b.den a.den]

theorem mul_assoc (a b c : Q) : (a * b) * c ≈ a * (b * c) := by
  show (a.num * b.num * c.num) * (a.den * (b.den * c.den)) =
       (a.num * (b.num * c.num)) * (a.den * b.den * c.den)
  rw [Int.mul_assoc a.num b.num c.num, Int.mul_assoc a.den b.den c.den]

theorem mul_one (a : Q) : a * one ≈ a := by
  show (a.num * 1) * a.den = a.num * (a.den * 1)
  simp

theorem one_mul (a : Q) : one * a ≈ a :=
  eqv_trans (mul_comm one a) (mul_one a)

theorem mul_zero (a : Q) : a * zero ≈ zero := by
  show (a.num * 0) * 1 = 0 * (a.den * 1)
  simp

theorem zero_mul (a : Q) : zero * a ≈ zero :=
  eqv_trans (mul_comm zero a) (mul_zero a)

theorem mul_congr {a1 a2 b1 b2 : Q} (ha : a1 ≈ a2) (hb : b1 ≈ b2) : a1 * b1 ≈ a2 * b2 := by
  show (a1.num * b1.num) * (a2.den * b2.den) = (a2.num * b2.num) * (a1.den * b1.den)
  calc (a1.num * b1.num) * (a2.den * b2.den)
      = (a1.num * a2.den) * (b1.num * b2.den) := by
        rw [Int.mul_assoc, ← Int.mul_assoc b1.num a2.den b2.den, Int.mul_comm b1.num a2.den,
            Int.mul_assoc a2.den b1.num b2.den, ← Int.mul_assoc]
    _ = (a2.num * a1.den) * (b2.num * b1.den) := by rw [ha, hb]
    _ = (a2.num * b2.num) * (a1.den * b1.den) := by
        rw [Int.mul_assoc, ← Int.mul_assoc a1.den b2.num b1.den, Int.mul_comm a1.den b2.num,
            Int.mul_assoc b2.num a1.den b1.den, ← Int.mul_assoc]

theorem mul_add (a b c : Q) : a * (b + c) ≈ a * b + a * c := by
  show (a.num * (b.num * c.den + c.num * b.den)) * ((a.den * b.den) * (a.den * c.den)) =
       ((a.num * b.num) * (a.den * c.den) + (a.num * c.num) * (a.den * b.den)) * (a.den * (b.den * c.den))
  rw [Int.mul_add, Int.add_mul, Int.add_mul]
  have h1 : (a.num * (b.num * c.den)) * ((a.den * b.den) * (a.den * c.den)) =
            ((a.num * b.num) * (a.den * c.den)) * (a.den * (b.den * c.den)) := by
    simp only [Int.mul_assoc]
    congr 2
    have s1 : c.den * (a.den * (b.den * (a.den * c.den))) = a.den * (c.den * (a.den * (b.den * c.den))) := by
      calc c.den * (a.den * (b.den * (a.den * c.den)))
          = (c.den * a.den) * (b.den * (a.den * c.den)) := (Int.mul_assoc _ _ _).symm
        _ = (a.den * c.den) * (b.den * (a.den * c.den)) := by rw [Int.mul_comm c.den a.den]
        _ = a.den * (c.den * (b.den * (a.den * c.den))) := Int.mul_assoc _ _ _
        _ = a.den * (c.den * (a.den * (b.den * c.den))) := by
            congr 2
            rw [← Int.mul_assoc b.den a.den c.den, Int.mul_comm b.den a.den, Int.mul_assoc]
    exact s1
  have h2 : (a.num * (c.num * b.den)) * ((a.den * b.den) * (a.den * c.den)) =
            ((a.num * c.num) * (a.den * b.den)) * (a.den * (b.den * c.den)) := by
    simp only [Int.mul_assoc]
    congr 2
    calc b.den * (a.den * (b.den * (a.den * c.den)))
        = (b.den * a.den) * (b.den * (a.den * c.den)) := (Int.mul_assoc _ _ _).symm
      _ = (a.den * b.den) * (b.den * (a.den * c.den)) := by rw [Int.mul_comm b.den a.den]
      _ = a.den * (b.den * (b.den * (a.den * c.den))) := Int.mul_assoc _ _ _
      _ = a.den * (b.den * (a.den * (b.den * c.den))) := by
          congr 2
          rw [← Int.mul_assoc b.den a.den c.den, Int.mul_comm b.den a.den, Int.mul_assoc]
  rw [h1, h2]

theorem add_mul (a b c : Q) : (a + b) * c ≈ a * c + b * c :=
  eqv_trans (mul_comm (a + b) c)
    (eqv_trans (mul_add c a b) (add_congr (mul_comm c a) (mul_comm c b)))

theorem add_sub_cancel (a b : Q) : a + (b - a) ≈ b := by
  show (a.num * (b.den * a.den) + (b.num * a.den + (-a.num) * b.den) * a.den) * b.den =
       b.num * (a.den * (b.den * a.den))
  rw [Int.neg_mul, Int.add_mul (b.num * a.den), Int.neg_mul]
  have h1 : a.num * (b.den * a.den) + (b.num * a.den * a.den + -(a.num * b.den * a.den)) =
            b.num * a.den * a.den := by
    rw [Int.mul_assoc a.num b.den a.den]; omega
  rw [h1]
  calc b.num * a.den * a.den * b.den
      = b.num * (a.den * (a.den * b.den)) := by simp only [Int.mul_assoc]
    _ = b.num * (a.den * (b.den * a.den)) := by rw [Int.mul_comm a.den b.den]

theorem add_le_add {a1 a2 b1 b2 : Q} (ha : a1 ≤ a2) (hb : b1 ≤ b2) : a1 + b1 ≤ a2 + b2 := by
  show (a1.num * b1.den + b1.num * a1.den) * (a2.den * b2.den) ≤
       (a2.num * b2.den + b2.num * a2.den) * (a1.den * b1.den)
  rw [Int.add_mul, Int.add_mul]
  have h1 : a1.num * b1.den * (a2.den * b2.den) ≤ a2.num * b2.den * (a1.den * b1.den) := by
    have p1 : 0 ≤ b1.den * b2.den := Int.le_of_lt (Int.mul_pos b1.den_pos b2.den_pos)
    have h := Int.mul_le_mul_of_nonneg_right ha p1
    have l1 : a1.num * b1.den * (a2.den * b2.den) = (a1.num * a2.den) * (b1.den * b2.den) := by
      rw [Int.mul_assoc, ← Int.mul_assoc b1.den a2.den b2.den, Int.mul_comm b1.den a2.den,
          Int.mul_assoc a2.den b1.den b2.den, ← Int.mul_assoc]
    have r1 : a2.num * b2.den * (a1.den * b1.den) = (a2.num * a1.den) * (b1.den * b2.den) := by
      rw [Int.mul_assoc, Int.mul_comm a1.den b1.den, ← Int.mul_assoc b2.den b1.den a1.den,
          Int.mul_comm (b2.den * b1.den) a1.den, Int.mul_comm b2.den b1.den, ← Int.mul_assoc]
    rw [l1, r1]; exact h
  have h2 : b1.num * a1.den * (a2.den * b2.den) ≤ b2.num * a2.den * (a1.den * b1.den) := by
    have p2 : 0 ≤ a1.den * a2.den := Int.le_of_lt (Int.mul_pos a1.den_pos a2.den_pos)
    have h := Int.mul_le_mul_of_nonneg_right hb p2
    have l2 : b1.num * a1.den * (a2.den * b2.den) = (b1.num * b2.den) * (a1.den * a2.den) := by
      rw [Int.mul_assoc, Int.mul_comm a2.den b2.den, ← Int.mul_assoc a1.den b2.den a2.den,
          Int.mul_comm a1.den b2.den, Int.mul_assoc b2.den a1.den a2.den, ← Int.mul_assoc]
    have r2 : b2.num * a2.den * (a1.den * b1.den) = (b2.num * b1.den) * (a1.den * a2.den) := by
      rw [Int.mul_assoc, Int.mul_comm a1.den b1.den, ← Int.mul_assoc a2.den b1.den a1.den,
          Int.mul_comm a2.den b1.den, Int.mul_assoc b1.den a2.den a1.den,
          Int.mul_comm a2.den a1.den, ← Int.mul_assoc]
    rw [l2, r2]; exact h
  exact Int.add_le_add h1 h2

theorem nonneg_iff (a : Q) : zero ≤ a ↔ 0 ≤ a.num := by
  constructor
  · intro h
    have : 0 * a.den ≤ a.num * 1 := h
    omega
  · intro h
    show 0 * a.den ≤ a.num * 1
    omega

theorem pos_iff (a : Q) : zero < a ↔ 0 < a.num := by
  constructor
  · intro h
    have : 0 * a.den < a.num * 1 := h
    omega
  · intro h
    show 0 * a.den < a.num * 1
    omega

theorem mul_nonneg {a b : Q} (ha : zero ≤ a) (hb : zero ≤ b) : zero ≤ a * b := by
  rw [nonneg_iff] at ha hb ⊢
  exact Int.mul_nonneg ha hb

theorem mul_pos {a b : Q} (ha : zero < a) (hb : zero < b) : zero < a * b := by
  rw [pos_iff] at ha hb ⊢
  exact Int.mul_pos ha hb

theorem mul_le_mul_of_nonneg_left {a b c : Q} (hc : zero ≤ c) (hab : a ≤ b) : c * a ≤ c * b := by
  rw [nonneg_iff] at hc
  show (c.num * a.num) * (c.den * b.den) ≤ (c.num * b.num) * (c.den * a.den)
  have h1 : (c.num * a.num) * (c.den * b.den) = (a.num * b.den) * (c.num * c.den) := by
    rw [Int.mul_comm c.num a.num, Int.mul_assoc, ← Int.mul_assoc c.num c.den b.den,
        Int.mul_comm (c.num * c.den) b.den, ← Int.mul_assoc]
  have h2 : (c.num * b.num) * (c.den * a.den) = (b.num * a.den) * (c.num * c.den) := by
    rw [Int.mul_comm c.num b.num, Int.mul_assoc, ← Int.mul_assoc c.num c.den a.den,
        Int.mul_comm (c.num * c.den) a.den, ← Int.mul_assoc]
  rw [h1, h2]
  exact Int.mul_le_mul_of_nonneg_right hab (Int.mul_nonneg hc (Int.le_of_lt c.den_pos))

theorem mul_le_mul_of_nonneg_right {a b c : Q} (hc : zero ≤ c) (hab : a ≤ b) : a * c ≤ b * c :=
  le_trans (le_of_eqv (mul_comm a c)) (le_trans (mul_le_mul_of_nonneg_left hc hab) (le_of_eqv (mul_comm c b)))

theorem mul_lt_mul_of_pos_left {a b c : Q} (hc : zero < c) (hab : a < b) : c * a < c * b := by
  rw [pos_iff] at hc
  show (c.num * a.num) * (c.den * b.den) < (c.num * b.num) * (c.den * a.den)
  have h1 : (c.num * a.num) * (c.den * b.den) = (a.num * b.den) * (c.num * c.den) := by
    rw [Int.mul_comm c.num a.num, Int.mul_assoc, ← Int.mul_assoc c.num c.den b.den,
        Int.mul_comm (c.num * c.den) b.den, ← Int.mul_assoc]
  have h2 : (c.num * b.num) * (c.den * a.den) = (b.num * a.den) * (c.num * c.den) := by
    rw [Int.mul_comm c.num b.num, Int.mul_assoc, ← Int.mul_assoc c.num c.den a.den,
        Int.mul_comm (c.num * c.den) a.den, ← Int.mul_assoc]
  rw [h1, h2]
  exact Int.mul_lt_mul_of_pos_right hab (Int.mul_pos hc c.den_pos)

theorem mul_lt_mul_of_pos_right {a b c : Q} (hc : zero < c) (hab : a < b) : a * c < b * c :=
  lt_of_le_of_lt (le_of_eqv (mul_comm a c)) (lt_of_lt_of_le (mul_lt_mul_of_pos_left hc hab) (le_of_eqv (mul_comm c b)))

theorem nonneg_of_mul_pos_left {c x : Q} (hc : zero < c) (h : zero ≤ c * x) : zero ≤ x := by
  rw [pos_iff] at hc
  rw [nonneg_iff] at h ⊢
  have hmul : 0 ≤ c.num * x.num := h
  cases int_lt_or_ge x.num 0 with
  | inl hx =>
    have : c.num * x.num < 0 := by
      have h1 : c.num * (-x.num) > 0 := Int.mul_pos hc (by omega)
      rw [Int.mul_neg] at h1
      omega
    omega
  | inr hx => exact hx

theorem sub_nonneg_of_le {a b : Q} (h : a ≤ b) : zero ≤ b - a := by
  rw [nonneg_iff]
  show 0 ≤ b.num * a.den + (-a.num) * b.den
  have hle : a.num * b.den ≤ b.num * a.den := h
  rw [Int.neg_mul]
  omega

theorem pow_nonneg {a : Q} (ha : zero ≤ a) : ∀ n, zero ≤ pow a n
  | 0 => show zero ≤ one by decide
  | n + 1 => mul_nonneg ha (pow_nonneg ha n)

theorem pow_pos {a : Q} (ha : zero < a) : ∀ n, zero < pow a n
  | 0 => show zero < one by decide
  | n + 1 => mul_pos ha (pow_pos ha n)

theorem pow_one_eqv : ∀ n, pow one n ≈ one
  | 0 => eqv_refl one
  | n + 1 => eqv_trans (mul_congr (eqv_refl one) (pow_one_eqv n)) (mul_one one)

theorem pow_congr {a b : Q} (h : a ≈ b) : ∀ n, pow a n ≈ pow b n
  | 0 => eqv_refl one
  | n + 1 => mul_congr h (pow_congr h n)

theorem pow_add (a : Q) (m n : Nat) : pow a (m + n) ≈ pow a m * pow a n := by
  induction m with
  | zero =>
    rw [Nat.zero_add]
    exact eqv_symm (one_mul (pow a n))
  | succ k ih =>
    rw [Nat.succ_add]
    exact eqv_trans (mul_congr (eqv_refl a) ih) (eqv_symm (mul_assoc a (pow a k) (pow a n)))

theorem pow_mul (a b : Q) : ∀ n, pow (a * b) n ≈ pow a n * pow b n
  | 0 => eqv_symm (mul_one one)
  | n + 1 => by
    have ih := pow_mul a b n
    calc pow (a * b) (n + 1)
        ≈ (a * b) * (pow a n * pow b n) := mul_congr (eqv_refl (a * b)) ih
      _ ≈ a * (b * (pow a n * pow b n)) := mul_assoc a b (pow a n * pow b n)
      _ ≈ a * ((b * pow a n) * pow b n) := mul_congr (eqv_refl a) (eqv_symm (mul_assoc b (pow a n) (pow b n)))
      _ ≈ a * ((pow a n * b) * pow b n) := mul_congr (eqv_refl a) (mul_congr (mul_comm b (pow a n)) (eqv_refl (pow b n)))
      _ ≈ a * (pow a n * (b * pow b n)) := mul_congr (eqv_refl a) (mul_assoc (pow a n) b (pow b n))
      _ ≈ (a * pow a n) * (b * pow b n) := eqv_symm (mul_assoc a (pow a n) (b * pow b n))

theorem ofInt_add (m n : Int) : ofInt (m + n) ≈ ofInt m + ofInt n := by
  show (m + n) * (1 * 1) = (m * 1 + n * 1) * 1
  simp

theorem ofInt_mul (m n : Int) : ofInt (m * n) ≈ ofInt m * ofInt n := by
  show (m * n) * (1 * 1) = (m * n) * 1
  simp

theorem ofInt_pow (m : Int) : ∀ n, ofInt (m ^ n) ≈ pow (ofInt m) n
  | 0 => by
    rw [Int.pow_zero]
    exact eqv_refl one
  | n + 1 => by
    rw [Int.pow_succ, Int.mul_comm]
    exact eqv_trans (ofInt_mul m (m ^ n)) (mul_congr (eqv_refl (ofInt m)) (ofInt_pow m n))

theorem sq_nonneg (a : Q) : zero ≤ a * a := by
  rw [nonneg_iff]
  show 0 ≤ a.num * a.num
  cases int_lt_or_ge a.num 0 with
  | inl h =>
    have hpos : 0 < (-a.num) * (-a.num) := Int.mul_pos (by omega) (by omega)
    rw [Int.neg_mul, Int.mul_neg, Int.neg_neg] at hpos
    exact Int.le_of_lt hpos
  | inr h => exact Int.mul_nonneg h h

theorem quad_nonneg (a : Q) : zero ≤ pow a 4 := by
  have h1 : pow a 4 ≈ (a * a) * (a * a) := by
    calc pow a 4 = a * (a * (a * (a * one))) := rfl
      _ ≈ a * (a * (a * a)) := mul_congr (eqv_refl a) (mul_congr (eqv_refl a) (mul_congr (eqv_refl a) (mul_one a)))
      _ ≈ a * ((a * a) * a) := mul_congr (eqv_refl a) (eqv_symm (mul_assoc a a a))
      _ ≈ (a * (a * a)) * a := eqv_symm (mul_assoc a (a * a) a)
      _ ≈ ((a * a) * a) * a := mul_congr (eqv_symm (mul_assoc a a a)) (eqv_refl a)
      _ ≈ (a * a) * (a * a) := mul_assoc (a * a) a a
  exact le_trans (sq_nonneg (a * a)) (le_of_eqv (eqv_symm h1))

end Q

-- ============================================================================
-- SECTION 2: FINITE SUMS, BINOMIAL THEOREM, AND DEGREE-12 BERNSTEIN SOUNDNESS
-- ============================================================================

def choose : Nat → Nat → Nat
  | _, 0 => 1
  | 0, _ + 1 => 0
  | n + 1, k + 1 => choose n k + choose n (k + 1)

def sumFin : Nat → (Nat → Q) → Q
  | 0, _ => Q.zero
  | n + 1, f => sumFin n f + f n

def sumInt : Nat → (Nat → Int) → Int
  | 0, _ => 0
  | n + 1, f => sumInt n f + f n

theorem sumFin_congr {n : Nat} {f g : Nat → Q} (h : ∀ i, i < n → f i ≈ g i) :
    sumFin n f ≈ sumFin n g := by
  induction n with
  | zero => exact Q.eqv_refl Q.zero
  | succ k ih =>
    exact Q.add_congr (ih (fun i hi => h i (Nat.lt_succ_of_lt hi))) (h k (Nat.lt_succ_self k))

theorem sumFin_add (n : Nat) (f g : Nat → Q) :
    sumFin n (fun i => f i + g i) ≈ sumFin n f + sumFin n g := by
  induction n with
  | zero => exact Q.eqv_symm (Q.add_zero Q.zero)
  | succ k ih =>
    calc sumFin k (fun i => f i + g i) + (f k + g k)
        ≈ (sumFin k f + sumFin k g) + (f k + g k) := Q.add_congr ih (Q.eqv_refl _)
      _ ≈ sumFin k f + (sumFin k g + (f k + g k)) := Q.add_assoc _ _ _
      _ ≈ sumFin k f + ((sumFin k g + f k) + g k) := Q.add_congr (Q.eqv_refl _) (Q.eqv_symm (Q.add_assoc _ _ _))
      _ ≈ sumFin k f + ((f k + sumFin k g) + g k) := Q.add_congr (Q.eqv_refl _) (Q.add_congr (Q.add_comm _ _) (Q.eqv_refl _))
      _ ≈ sumFin k f + (f k + (sumFin k g + g k)) := Q.add_congr (Q.eqv_refl _) (Q.add_assoc _ _ _)
      _ ≈ (sumFin k f + f k) + (sumFin k g + g k) := Q.eqv_symm (Q.add_assoc _ _ _)

theorem sumFin_mul_left (c : Q) (n : Nat) (f : Nat → Q) :
    c * sumFin n f ≈ sumFin n (fun i => c * f i) := by
  induction n with
  | zero => exact Q.mul_zero c
  | succ k ih =>
    exact Q.eqv_trans (Q.mul_add c (sumFin k f) (f k)) (Q.add_congr ih (Q.eqv_refl _))

theorem sumFin_mul_right (c : Q) (n : Nat) (f : Nat → Q) :
    sumFin n f * c ≈ sumFin n (fun i => f i * c) := by
  induction n with
  | zero => exact Q.zero_mul c
  | succ k ih =>
    exact Q.eqv_trans (Q.add_mul (sumFin k f) (f k) c) (Q.add_congr ih (Q.eqv_refl _))

theorem sumFin_nonneg {n : Nat} {f : Nat → Q} (h : ∀ i, i < n → Q.zero ≤ f i) :
    Q.zero ≤ sumFin n f := by
  induction n with
  | zero => exact Q.le_refl Q.zero
  | succ k ih =>
    have h1 := ih (fun i hi => h i (Nat.lt_succ_of_lt hi))
    have h2 := h k (Nat.lt_succ_self k)
    exact Q.le_trans (Q.le_of_eqv (Q.eqv_symm (Q.add_zero Q.zero))) (Q.add_le_add h1 h2)

theorem ofInt_sumInt (n : Nat) (f : Nat → Int) :
    Q.ofInt (sumInt n f) ≈ sumFin n (fun i => Q.ofInt (f i)) := by
  induction n with
  | zero => exact Q.eqv_refl Q.zero
  | succ k ih =>
    exact Q.eqv_trans (Q.ofInt_add (sumInt k f) (f k)) (Q.add_congr ih (Q.eqv_refl _))

theorem sumFin_succ_shift (n : Nat) (f : Nat → Q) :
    sumFin (n + 1) f ≈ f 0 + sumFin n (fun i => f (i + 1)) := by
  induction n with
  | zero =>
    calc Q.zero + f 0 ≈ f 0 := Q.zero_add (f 0)
      _ ≈ f 0 + Q.zero := Q.eqv_symm (Q.add_zero (f 0))
  | succ k ih =>
    calc sumFin (k + 1) f + f (k + 1)
        ≈ (f 0 + sumFin k (fun i => f (i + 1))) + f (k + 1) := Q.add_congr ih (Q.eqv_refl _)
      _ ≈ f 0 + (sumFin k (fun i => f (i + 1)) + f (k + 1)) := Q.add_assoc _ _ _

theorem choose_self : ∀ n, choose n n = 1
  | 0 => rfl
  | n + 1 => by
    show choose n n + choose n (n + 1) = 1
    have h0 : ∀ m k, m < k → choose m k = 0 := by
      intro m
      induction m with
      | zero => intro k hk; cases k with | zero => omega | succ _ => rfl
      | succ m ihm =>
        intro k hk
        cases k with
        | zero => omega
        | succ k =>
          show choose m k + choose m (k + 1) = 0
          rw [ihm k (by omega), ihm (k + 1) (by omega)]
    rw [choose_self n, h0 n (n + 1) (by omega)]

theorem binomial_theorem (a b : Q) : ∀ n,
    Q.pow (a + b) n ≈ sumFin (n + 1) (fun k => Q.ofNat (choose n k) * Q.pow a k * Q.pow b (n - k))
  | 0 => by
    show Q.one ≈ Q.zero + Q.ofNat 1 * Q.one * Q.one
    calc Q.one ≈ Q.zero + Q.one := Q.eqv_symm (Q.zero_add Q.one)
      _ ≈ Q.zero + Q.ofNat 1 * Q.one * Q.one := Q.add_congr (Q.eqv_refl _)
          (Q.eqv_symm (Q.eqv_trans (Q.mul_one _) (Q.one_mul _)))
  | n + 1 => by
    have ih := binomial_theorem a b n
    let g := fun k => Q.ofNat (choose n k) * Q.pow a k * Q.pow b (n - k)
    let h := fun k => Q.ofNat (choose (n + 1) k) * Q.pow a k * Q.pow b (n + 1 - k)
    have hsplit : Q.pow (a + b) (n + 1) ≈ sumFin (n + 1) (fun k => a * g k) + sumFin (n + 1) (fun k => b * g k) := by
      calc (a + b) * Q.pow (a + b) n
          ≈ (a + b) * sumFin (n + 1) g := Q.mul_congr (Q.eqv_refl _) ih
        _ ≈ a * sumFin (n + 1) g + b * sumFin (n + 1) g := Q.add_mul a b (sumFin (n + 1) g)
        _ ≈ sumFin (n + 1) (fun k => a * g k) + sumFin (n + 1) (fun k => b * g k) :=
            Q.add_congr (sumFin_mul_left a (n + 1) g) (sumFin_mul_left b (n + 1) g)
    have hfirst : sumFin (n + 1) (fun k => a * g k) ≈ sumFin n (fun k => a * g k) + h (n + 1) := by
      apply Q.add_congr (Q.eqv_refl _)
      show a * (Q.ofNat (choose n n) * Q.pow a n * Q.pow b (n - n)) ≈
           Q.ofNat (choose (n + 1) (n + 1)) * Q.pow a (n + 1) * Q.pow b (n + 1 - (n + 1))
      rw [choose_self n, choose_self (n + 1), Nat.sub_self, Nat.sub_self]
      calc a * (Q.one * Q.pow a n * Q.one)
          ≈ a * (Q.pow a n * Q.one) := Q.mul_congr (Q.eqv_refl _) (Q.mul_congr (Q.one_mul _) (Q.eqv_refl _))
        _ ≈ a * Q.pow a n := Q.mul_congr (Q.eqv_refl _) (Q.mul_one _)
        _ ≈ Q.one * (a * Q.pow a n) := Q.eqv_symm (Q.one_mul _)
        _ ≈ Q.one * (a * Q.pow a n) * Q.one := Q.eqv_symm (Q.mul_one _)
    have hsecond : sumFin (n + 1) (fun k => b * g k) ≈ h 0 + sumFin n (fun k => b * g (k + 1)) := by
      refine Q.eqv_trans (sumFin_succ_shift n (fun k => b * g k)) ?_
      apply Q.add_congr _ (Q.eqv_refl _)
      show b * (Q.ofNat (choose n 0) * Q.pow a 0 * Q.pow b (n - 0)) ≈
           Q.ofNat (choose (n + 1) 0) * Q.pow a 0 * Q.pow b (n + 1 - 0)
      have hc0 : choose n 0 = 1 := by cases n <;> rfl
      have hc1 : choose (n + 1) 0 = 1 := rfl
      rw [hc0, hc1, Nat.sub_zero, Nat.sub_zero]
      calc b * (Q.one * Q.one * Q.pow b n)
          ≈ b * (Q.one * Q.pow b n) := Q.mul_congr (Q.eqv_refl _) (Q.mul_congr (Q.mul_one _) (Q.eqv_refl _))
        _ ≈ b * Q.pow b n := Q.mul_congr (Q.eqv_refl _) (Q.one_mul _)
        _ ≈ Q.one * (b * Q.pow b n) := Q.eqv_symm (Q.one_mul _)
        _ ≈ (Q.one * Q.one) * (b * Q.pow b n) := Q.mul_congr (Q.eqv_symm (Q.mul_one _)) (Q.eqv_refl _)
    have hmid : sumFin n (fun k => a * g k) + sumFin n (fun k => b * g (k + 1)) ≈
                sumFin n (fun k => h (k + 1)) := by
      refine Q.eqv_trans (Q.eqv_symm (sumFin_add n (fun k => a * g k) (fun k => b * g (k + 1)))) ?_
      apply sumFin_congr
      intro k hk
      show a * (Q.ofNat (choose n k) * Q.pow a k * Q.pow b (n - k)) +
           b * (Q.ofNat (choose n (k + 1)) * Q.pow a (k + 1) * Q.pow b (n - (k + 1))) ≈
           Q.ofNat (choose (n + 1) (k + 1)) * Q.pow a (k + 1) * Q.pow b (n + 1 - (k + 1))
      have hsub : n - k = (n - (k + 1)) + 1 := by omega
      have hsub2 : n + 1 - (k + 1) = n - k := by omega
      rw [hsub2]
      have ht1 : a * (Q.ofNat (choose n k) * Q.pow a k * Q.pow b (n - k)) ≈
                 Q.ofNat (choose n k) * Q.pow a (k + 1) * Q.pow b (n - k) := by
        calc a * (Q.ofNat (choose n k) * Q.pow a k * Q.pow b (n - k))
            ≈ (a * (Q.ofNat (choose n k) * Q.pow a k)) * Q.pow b (n - k) := Q.eqv_symm (Q.mul_assoc _ _ _)
          _ ≈ ((a * Q.ofNat (choose n k)) * Q.pow a k) * Q.pow b (n - k) := Q.mul_congr (Q.eqv_symm (Q.mul_assoc _ _ _)) (Q.eqv_refl _)
          _ ≈ ((Q.ofNat (choose n k) * a) * Q.pow a k) * Q.pow b (n - k) := Q.mul_congr (Q.mul_congr (Q.mul_comm _ _) (Q.eqv_refl _)) (Q.eqv_refl _)
          _ ≈ (Q.ofNat (choose n k) * (a * Q.pow a k)) * Q.pow b (n - k) := Q.mul_congr (Q.mul_assoc _ _ _) (Q.eqv_refl _)
      have ht2 : b * (Q.ofNat (choose n (k + 1)) * Q.pow a (k + 1) * Q.pow b (n - (k + 1))) ≈
                 Q.ofNat (choose n (k + 1)) * Q.pow a (k + 1) * Q.pow b (n - k) := by
        rw [hsub]
        calc b * (Q.ofNat (choose n (k + 1)) * Q.pow a (k + 1) * Q.pow b (n - (k + 1)))
            ≈ (Q.ofNat (choose n (k + 1)) * Q.pow a (k + 1) * Q.pow b (n - (k + 1))) * b := Q.mul_comm _ _
          _ ≈ (Q.ofNat (choose n (k + 1)) * Q.pow a (k + 1)) * (Q.pow b (n - (k + 1)) * b) := Q.mul_assoc _ _ _
          _ ≈ (Q.ofNat (choose n (k + 1)) * Q.pow a (k + 1)) * (b * Q.pow b (n - (k + 1))) :=
              Q.mul_congr (Q.eqv_refl _) (Q.mul_comm _ _)
      have hch : Q.ofNat (choose (n + 1) (k + 1)) ≈ Q.ofNat (choose n k) + Q.ofNat (choose n (k + 1)) := by
        show Q.ofInt ((choose n k + choose n (k + 1) : Nat) : Int) ≈ Q.ofInt (choose n k) + Q.ofInt (choose n (k + 1))
        rw [Int.natCast_add]
        exact Q.ofInt_add _ _
      calc a * (Q.ofNat (choose n k) * Q.pow a k * Q.pow b (n - k)) +
           b * (Q.ofNat (choose n (k + 1)) * Q.pow a (k + 1) * Q.pow b (n - (k + 1)))
          ≈ Q.ofNat (choose n k) * Q.pow a (k + 1) * Q.pow b (n - k) +
            Q.ofNat (choose n (k + 1)) * Q.pow a (k + 1) * Q.pow b (n - k) := Q.add_congr ht1 ht2
        _ ≈ (Q.ofNat (choose n k) * Q.pow a (k + 1) + Q.ofNat (choose n (k + 1)) * Q.pow a (k + 1)) * Q.pow b (n - k) :=
            Q.eqv_symm (Q.add_mul _ _ _)
        _ ≈ ((Q.ofNat (choose n k) + Q.ofNat (choose n (k + 1))) * Q.pow a (k + 1)) * Q.pow b (n - k) :=
            Q.mul_congr (Q.eqv_symm (Q.add_mul _ _ _)) (Q.eqv_refl _)
        _ ≈ (Q.ofNat (choose (n + 1) (k + 1)) * Q.pow a (k + 1)) * Q.pow b (n - k) :=
            Q.mul_congr (Q.mul_congr (Q.eqv_symm hch) (Q.eqv_refl _)) (Q.eqv_refl _)
    calc Q.pow (a + b) (n + 1)
        ≈ sumFin (n + 1) (fun k => a * g k) + sumFin (n + 1) (fun k => b * g k) := hsplit
      _ ≈ (sumFin n (fun k => a * g k) + h (n + 1)) + (h 0 + sumFin n (fun k => b * g (k + 1))) :=
          Q.add_congr hfirst hsecond
      _ ≈ ((sumFin n (fun k => a * g k) + h (n + 1)) + h 0) + sumFin n (fun k => b * g (k + 1)) :=
          Q.eqv_symm (Q.add_assoc _ _ _)
      _ ≈ (h 0 + (sumFin n (fun k => a * g k) + h (n + 1))) + sumFin n (fun k => b * g (k + 1)) :=
          Q.add_congr (Q.add_comm _ _) (Q.eqv_refl _)
      _ ≈ ((h 0 + sumFin n (fun k => a * g k)) + h (n + 1)) + sumFin n (fun k => b * g (k + 1)) :=
          Q.add_congr (Q.eqv_symm (Q.add_assoc _ _ _)) (Q.eqv_refl _)
      _ ≈ (h 0 + sumFin n (fun k => a * g k)) + (h (n + 1) + sumFin n (fun k => b * g (k + 1))) :=
          Q.add_assoc _ _ _
      _ ≈ (h 0 + sumFin n (fun k => a * g k)) + (sumFin n (fun k => b * g (k + 1)) + h (n + 1)) :=
          Q.add_congr (Q.eqv_refl _) (Q.add_comm _ _)
      _ ≈ ((h 0 + sumFin n (fun k => a * g k)) + sumFin n (fun k => b * g (k + 1))) + h (n + 1) :=
          Q.eqv_symm (Q.add_assoc _ _ _)
      _ ≈ (h 0 + (sumFin n (fun k => a * g k) + sumFin n (fun k => b * g (k + 1)))) + h (n + 1) :=
          Q.add_congr (Q.add_assoc _ _ _) (Q.eqv_refl _)
      _ ≈ (h 0 + sumFin n (fun k => h (k + 1))) + h (n + 1) :=
          Q.add_congr (Q.add_congr (Q.eqv_refl _) hmid) (Q.eqv_refl _)
      _ ≈ sumFin (n + 1) h + h (n + 1) :=
          Q.add_congr (Q.eqv_symm (sumFin_succ_shift n h)) (Q.eqv_refl _)

theorem sumFin_swap_upper (n : Nat) (f : Nat → Nat → Q) :
    sumFin n (fun j => sumFin (n - j) (fun r => f j (j + r))) ≈
    sumFin n (fun i => sumFin (i + 1) (fun j => f j i)) := by
  induction n with
  | zero => exact Q.eqv_refl Q.zero
  | succ m ih =>
    have hsplit : sumFin (m + 1) (fun j => sumFin (m + 1 - j) (fun r => f j (j + r))) ≈
                  sumFin m (fun j => sumFin (m - j) (fun r => f j (j + r)) + f j m) + f m m := by
      have hlast : sumFin (m + 1 - m) (fun r => f m (m + r)) ≈ f m m := by
        have h1 : m + 1 - m = 1 := by omega
        rw [h1]
        show Q.zero + f m (m + 0) ≈ f m m
        rw [Nat.add_zero]
        exact Q.zero_add _
      apply Q.add_congr _ hlast
      apply sumFin_congr
      intro j hj
      have hs : m + 1 - j = (m - j) + 1 := by omega
      rw [hs]
      show sumFin (m - j) (fun r => f j (j + r)) + f j (j + (m - j)) ≈
           sumFin (m - j) (fun r => f j (j + r)) + f j m
      have hjm : j + (m - j) = m := by omega
      rw [hjm]
      exact Q.eqv_refl _
    calc sumFin (m + 1) (fun j => sumFin (m + 1 - j) (fun r => f j (j + r)))
        ≈ sumFin m (fun j => sumFin (m - j) (fun r => f j (j + r)) + f j m) + f m m := hsplit
      _ ≈ (sumFin m (fun j => sumFin (m - j) (fun r => f j (j + r))) + sumFin m (fun j => f j m)) + f m m :=
          Q.add_congr (sumFin_add m _ _) (Q.eqv_refl _)
      _ ≈ sumFin m (fun j => sumFin (m - j) (fun r => f j (j + r))) + (sumFin m (fun j => f j m) + f m m) :=
          Q.add_assoc _ _ _
      _ ≈ sumFin m (fun i => sumFin (i + 1) (fun j => f j i)) + sumFin (m + 1) (fun j => f j m) :=
          Q.add_congr ih (Q.eqv_refl _)

theorem sumFin_swap_lower (n : Nat) (f : Nat → Nat → Q) :
    sumFin n (fun k => sumFin (k + 1) (fun j => f k j)) ≈
    sumFin n (fun j => sumFin (n - j) (fun r => f (j + r) j)) :=
  Q.eqv_symm (sumFin_swap_upper n (fun j k => f k j))

-- Degree-12 Polynomials and Exact Integer Bernstein Conversion (M = 27720 = lcm_{j=0..12} C(12,j))

def coeffAt (cs : List Int) (k : Nat) : Int :=
  match cs, k with
  | [], _ => 0
  | c :: _, 0 => c
  | _ :: rest, k + 1 => coeffAt rest k

def evalPolyN (n : Nat) (cs : List Int) (x : Q) : Q :=
  sumFin n (fun k => Q.ofInt (coeffAt cs k) * Q.pow x k)

def evalPoly12 (cs : List Int) (x : Q) : Q := evalPolyN 13 cs x

def shiftedCoeff12 (cs : List Int) (p0 p1 q : Int) (j : Nat) : Int :=
  sumInt (13 - j) (fun r =>
    let k := j + r
    coeffAt cs k * (q ^ (12 - k)) * (choose k j : Int) * (p0 ^ (k - j)) * ((p1 - p0) ^ j))

def bernCoeff12 (cs : List Int) (p0 p1 q : Int) (i : Nat) : Int :=
  sumInt (i + 1) (fun j =>
    shiftedCoeff12 cs p0 p1 q j * (choose i j : Int) * ((27720 / choose 12 j : Nat) : Int))

def checkBern12Interval (cs : List Int) (p0 p1 q : Int) : Bool :=
  (0 < q) && (p0 < p1) &&
  (List.range 13).all (fun i => decide (0 ≤ bernCoeff12 cs p0 p1 q i))

-- Unused old checkBern12Partition removed (using checkBern12PartitionNonEmpty below)

private theorem bern12_binom_scale :
    ∀ i, i < 13 → ∀ j, j ≤ i →
      27720 * choose (12 - j) (i - j) = choose i j * (27720 / choose 12 j) * choose 12 i := by
  decide

theorem bernstein12_interval_nonneg (cs : List Int) (p0 p1 q : Int) (hq : 0 < q) (hord : p0 < p1)
    (hbern : ∀ i, i < 13 → 0 ≤ bernCoeff12 cs p0 p1 q i) :
    ∀ s : Q, (⟨p0, q, hq⟩ : Q) ≤ s → s ≤ ⟨p1, q, hq⟩ → Q.zero ≤ evalPoly12 cs s := by
  intro s hs0 hs1
  let L : Int := p1 - p0
  have hL : 0 < L := by omega
  let qQ : Q := Q.ofInt q
  let p0Q : Q := Q.ofInt p0
  let LQ : Q := Q.ofInt L
  have hqQ : Q.zero < qQ := by rw [Q.pos_iff]; exact hq
  -- Define t = (q * s - p0) / L in [0, 1]
  let t : Q := ⟨q * s.num - p0 * s.den, L * s.den, Int.mul_pos hL s.den_pos⟩
  have ht0 : Q.zero ≤ t := by
    rw [Q.nonneg_iff]
    have h : p0 * s.den ≤ s.num * q := hs0
    rw [Int.mul_comm s.num q] at h
    show 0 ≤ q * s.num - p0 * s.den
    omega
  have ht1 : t ≤ Q.one := by
    show (q * s.num - p0 * s.den) * 1 ≤ 1 * (L * s.den)
    have h : s.num * q ≤ p1 * s.den := hs1
    rw [Int.mul_comm s.num q] at h
    have hLs : L * s.den = p1 * s.den - p0 * s.den := by
      show (p1 - p0) * s.den = p1 * s.den - p0 * s.den
      exact Int.sub_mul p1 p0 s.den
    rw [hLs]
    omega
  have h1mt : Q.zero ≤ Q.one - t := Q.sub_nonneg_of_le ht1
  -- Key affine identity: q * s ≈ p0 + L * t
  have hqs : qQ * s ≈ p0Q + LQ * t := by
    show (q * s.num) * (1 * (1 * (L * s.den))) =
         (p0 * (1 * (L * s.den)) + (L * (q * s.num - p0 * s.den)) * 1) * (1 * s.den)
    simp only [Int.one_mul, Int.mul_one]
    rw [Int.mul_sub]
    have hcan : p0 * (L * s.den) + (L * (q * s.num) - L * (p0 * s.den)) = L * (q * s.num) := by
      have hswap : L * (p0 * s.den) = p0 * (L * s.den) := by
        rw [← Int.mul_assoc, Int.mul_comm L p0, Int.mul_assoc]
      rw [hswap]; omega
    rw [hcan, Int.mul_comm L (q * s.num), Int.mul_assoc, Int.mul_comm L s.den, ← Int.mul_assoc, ← Int.mul_assoc,
        Int.mul_assoc (q * s.num) s.den L, Int.mul_comm s.den L, ← Int.mul_assoc]
  -- Step 1: q^12 * evalPoly12 cs s ≈ sum_{j=0}^{12} shiftedCoeff12(j) * t^j
  have hshift : Q.pow qQ 12 * evalPoly12 cs s ≈
      sumFin 13 (fun j => Q.ofInt (shiftedCoeff12 cs p0 p1 q j) * Q.pow t j) := by
    have h1 : Q.pow qQ 12 * evalPoly12 cs s ≈
        sumFin 13 (fun k => Q.ofInt (coeffAt cs k) * Q.pow qQ (12 - k) * Q.pow (p0Q + LQ * t) k) := by
      refine Q.eqv_trans (sumFin_mul_left (Q.pow qQ 12) 13 _) ?_
      apply sumFin_congr
      intro k hk
      have hk12 : (12 - k) + k = 12 := by omega
      have hqk : Q.pow qQ 12 ≈ Q.pow qQ (12 - k) * Q.pow qQ k := by
        have h := Q.pow_add qQ (12 - k) k
        rwa [hk12] at h
      have hpow : Q.pow qQ k * Q.pow s k ≈ Q.pow (p0Q + LQ * t) k :=
        Q.eqv_trans (Q.eqv_symm (Q.pow_mul qQ s k)) (Q.pow_congr hqs k)
      calc Q.pow qQ 12 * (Q.ofInt (coeffAt cs k) * Q.pow s k)
          ≈ (Q.pow qQ (12 - k) * Q.pow qQ k) * (Q.ofInt (coeffAt cs k) * Q.pow s k) :=
            Q.mul_congr hqk (Q.eqv_refl _)
        _ ≈ Q.pow qQ (12 - k) * (Q.pow qQ k * (Q.ofInt (coeffAt cs k) * Q.pow s k)) :=
            Q.mul_assoc _ _ _
        _ ≈ Q.pow qQ (12 - k) * ((Q.pow qQ k * Q.ofInt (coeffAt cs k)) * Q.pow s k) :=
            Q.mul_congr (Q.eqv_refl _) (Q.eqv_symm (Q.mul_assoc _ _ _))
        _ ≈ Q.pow qQ (12 - k) * ((Q.ofInt (coeffAt cs k) * Q.pow qQ k) * Q.pow s k) :=
            Q.mul_congr (Q.eqv_refl _) (Q.mul_congr (Q.mul_comm _ _) (Q.eqv_refl _))
        _ ≈ Q.pow qQ (12 - k) * (Q.ofInt (coeffAt cs k) * (Q.pow qQ k * Q.pow s k)) :=
            Q.mul_congr (Q.eqv_refl _) (Q.mul_assoc _ _ _)
        _ ≈ (Q.pow qQ (12 - k) * Q.ofInt (coeffAt cs k)) * (Q.pow qQ k * Q.pow s k) :=
            Q.eqv_symm (Q.mul_assoc _ _ _)
        _ ≈ (Q.ofInt (coeffAt cs k) * Q.pow qQ (12 - k)) * Q.pow (p0Q + LQ * t) k :=
            Q.mul_congr (Q.mul_comm _ _) hpow
    have h2 : sumFin 13 (fun k => Q.ofInt (coeffAt cs k) * Q.pow qQ (12 - k) * Q.pow (p0Q + LQ * t) k) ≈
        sumFin 13 (fun k => sumFin (k + 1) (fun j =>
          Q.ofInt (coeffAt cs k * (q ^ (12 - k)) * (choose k j : Int) * (p0 ^ (k - j)) * (L ^ j)) * Q.pow t j)) := by
      apply sumFin_congr
      intro k hk
      have hb := Q.eqv_trans (Q.pow_congr (Q.add_comm p0Q (LQ * t)) k) (binomial_theorem (LQ * t) p0Q k)
      refine Q.eqv_trans (Q.mul_congr (Q.eqv_refl _) hb) ?_
      refine Q.eqv_trans (sumFin_mul_left _ (k + 1) _) ?_
      apply sumFin_congr
      intro j hj
      have hterm : Q.ofInt (coeffAt cs k * (q ^ (12 - k)) * (choose k j : Int) * (p0 ^ (k - j)) * (L ^ j)) ≈
          (Q.ofInt (coeffAt cs k) * Q.pow qQ (12 - k)) *
          (Q.ofNat (choose k j) * Q.pow LQ j * Q.pow p0Q (k - j)) := by
        calc Q.ofInt (coeffAt cs k * (q ^ (12 - k)) * (choose k j : Int) * (p0 ^ (k - j)) * (L ^ j))
            ≈ Q.ofInt (coeffAt cs k * (q ^ (12 - k)) * (choose k j : Int) * (p0 ^ (k - j))) * Q.ofInt (L ^ j) := Q.ofInt_mul _ _
          _ ≈ (Q.ofInt (coeffAt cs k * (q ^ (12 - k)) * (choose k j : Int)) * Q.ofInt (p0 ^ (k - j))) * Q.pow LQ j :=
              Q.mul_congr (Q.ofInt_mul _ _) (Q.ofInt_pow L j)
          _ ≈ ((Q.ofInt (coeffAt cs k * (q ^ (12 - k))) * Q.ofNat (choose k j)) * Q.pow p0Q (k - j)) * Q.pow LQ j :=
              Q.mul_congr (Q.mul_congr (Q.ofInt_mul _ _) (Q.ofInt_pow p0 (k - j))) (Q.eqv_refl _)
          _ ≈ (((Q.ofInt (coeffAt cs k) * Q.pow qQ (12 - k)) * Q.ofNat (choose k j)) * Q.pow p0Q (k - j)) * Q.pow LQ j :=
              Q.mul_congr (Q.mul_congr (Q.mul_congr (Q.eqv_trans (Q.ofInt_mul _ _) (Q.mul_congr (Q.eqv_refl _) (Q.ofInt_pow q (12 - k)))) (Q.eqv_refl _)) (Q.eqv_refl _)) (Q.eqv_refl _)
          _ ≈ (Q.ofInt (coeffAt cs k) * Q.pow qQ (12 - k)) * (Q.ofNat (choose k j) * (Q.pow p0Q (k - j) * Q.pow LQ j)) :=
              Q.eqv_trans (Q.mul_assoc _ _ _) (Q.mul_assoc _ _ _)
          _ ≈ (Q.ofInt (coeffAt cs k) * Q.pow qQ (12 - k)) * (Q.ofNat (choose k j) * (Q.pow LQ j * Q.pow p0Q (k - j))) :=
              Q.mul_congr (Q.eqv_refl _) (Q.mul_congr (Q.eqv_refl _) (Q.mul_comm _ _))
          _ ≈ (Q.ofInt (coeffAt cs k) * Q.pow qQ (12 - k)) * ((Q.ofNat (choose k j) * Q.pow LQ j) * Q.pow p0Q (k - j)) :=
              Q.mul_congr (Q.eqv_refl _) (Q.eqv_symm (Q.mul_assoc _ _ _))
      calc (Q.ofInt (coeffAt cs k) * Q.pow qQ (12 - k)) * (Q.ofNat (choose k j) * Q.pow (LQ * t) j * Q.pow p0Q (k - j))
          ≈ (Q.ofInt (coeffAt cs k) * Q.pow qQ (12 - k)) * (Q.ofNat (choose k j) * (Q.pow LQ j * Q.pow t j) * Q.pow p0Q (k - j)) :=
            Q.mul_congr (Q.eqv_refl _) (Q.mul_congr (Q.mul_congr (Q.eqv_refl _) (Q.pow_mul LQ t j)) (Q.eqv_refl _))
        _ ≈ (Q.ofInt (coeffAt cs k) * Q.pow qQ (12 - k)) * (((Q.ofNat (choose k j) * Q.pow LQ j) * Q.pow t j) * Q.pow p0Q (k - j)) :=
            Q.mul_congr (Q.eqv_refl _) (Q.mul_congr (Q.eqv_symm (Q.mul_assoc _ _ _)) (Q.eqv_refl _))
        _ ≈ (Q.ofInt (coeffAt cs k) * Q.pow qQ (12 - k)) * ((Q.ofNat (choose k j) * Q.pow LQ j) * (Q.pow t j * Q.pow p0Q (k - j))) :=
            Q.mul_congr (Q.eqv_refl _) (Q.mul_assoc _ _ _)
        _ ≈ (Q.ofInt (coeffAt cs k) * Q.pow qQ (12 - k)) * ((Q.ofNat (choose k j) * Q.pow LQ j) * (Q.pow p0Q (k - j) * Q.pow t j)) :=
            Q.mul_congr (Q.eqv_refl _) (Q.mul_congr (Q.eqv_refl _) (Q.mul_comm _ _))
        _ ≈ (Q.ofInt (coeffAt cs k) * Q.pow qQ (12 - k)) * (((Q.ofNat (choose k j) * Q.pow LQ j) * Q.pow p0Q (k - j)) * Q.pow t j) :=
            Q.mul_congr (Q.eqv_refl _) (Q.eqv_symm (Q.mul_assoc _ _ _))
        _ ≈ ((Q.ofInt (coeffAt cs k) * Q.pow qQ (12 - k)) * ((Q.ofNat (choose k j) * Q.pow LQ j) * Q.pow p0Q (k - j))) * Q.pow t j :=
            Q.eqv_symm (Q.mul_assoc _ _ _)
        _ ≈ Q.ofInt (coeffAt cs k * (q ^ (12 - k)) * (choose k j : Int) * (p0 ^ (k - j)) * (L ^ j)) * Q.pow t j :=
            Q.mul_congr (Q.eqv_symm hterm) (Q.eqv_refl _)
    have h3 := sumFin_swap_lower 13 (fun k j =>
      Q.ofInt (coeffAt cs k * (q ^ (12 - k)) * (choose k j : Int) * (p0 ^ (k - j)) * (L ^ j)) * Q.pow t j)
    refine Q.eqv_trans h1 (Q.eqv_trans h2 (Q.eqv_trans h3 ?_))
    apply sumFin_congr
    intro j hj
    exact Q.eqv_trans (Q.eqv_symm (sumFin_mul_right (Q.pow t j) (13 - j) _))
      (Q.mul_congr (Q.eqv_symm (ofInt_sumInt (13 - j) _)) (Q.eqv_refl _))
  -- Step 2: 27720 * sum_{j=0}^{12} q_j t^j ≈ sum_{i=0}^{12} bernCoeff12(i) * C(12,i) * t^i * (1-t)^(12-i)
  have hbern_id : Q.ofInt 27720 * sumFin 13 (fun j => Q.ofInt (shiftedCoeff12 cs p0 p1 q j) * Q.pow t j) ≈
      sumFin 13 (fun i => Q.ofInt (bernCoeff12 cs p0 p1 q i) * Q.ofNat (choose 12 i) * Q.pow t i * Q.pow (Q.one - t) (12 - i)) := by
    have h1 : Q.ofInt 27720 * sumFin 13 (fun j => Q.ofInt (shiftedCoeff12 cs p0 p1 q j) * Q.pow t j) ≈
        sumFin 13 (fun j => sumFin (13 - j) (fun r =>
          Q.ofInt (shiftedCoeff12 cs p0 p1 q j * (27720 * choose (12 - j) r : Nat)) *
          Q.pow t (j + r) * Q.pow (Q.one - t) (12 - (j + r)))) := by
      refine Q.eqv_trans (sumFin_mul_left (Q.ofInt 27720) 13 _) ?_
      apply sumFin_congr
      intro j hj
      have h1t : Q.one ≈ Q.pow (t + (Q.one - t)) (12 - j) :=
        Q.eqv_symm (Q.eqv_trans (Q.pow_congr (Q.add_sub_cancel t Q.one) (12 - j)) (Q.pow_one_eqv (12 - j)))
      have hbin := Q.eqv_trans h1t (binomial_theorem t (Q.one - t) (12 - j))
      have h13 : (12 - j) + 1 = 13 - j := by omega
      rw [h13] at hbin
      have hl : Q.ofInt 27720 * (Q.ofInt (shiftedCoeff12 cs p0 p1 q j) * Q.pow t j) ≈
          (Q.ofInt 27720 * (Q.ofInt (shiftedCoeff12 cs p0 p1 q j) * Q.pow t j)) *
          sumFin (13 - j) (fun r => Q.ofNat (choose (12 - j) r) * Q.pow t r * Q.pow (Q.one - t) (12 - j - r)) :=
        Q.eqv_trans (Q.eqv_symm (Q.mul_one _)) (Q.mul_congr (Q.eqv_refl _) hbin)
      refine Q.eqv_trans hl ?_
      refine Q.eqv_trans (sumFin_mul_left _ (13 - j) _) ?_
      apply sumFin_congr
      intro r hr
      have hsub : 12 - j - r = 12 - (j + r) := by omega
      rw [hsub]
      have hsc : Q.ofInt (shiftedCoeff12 cs p0 p1 q j * (27720 * choose (12 - j) r : Nat)) ≈
          Q.ofInt 27720 * Q.ofInt (shiftedCoeff12 cs p0 p1 q j) * Q.ofNat (choose (12 - j) r) := by
        rw [Int.natCast_mul]
        calc Q.ofInt (shiftedCoeff12 cs p0 p1 q j * (27720 * (choose (12 - j) r : Int)))
            ≈ Q.ofInt (shiftedCoeff12 cs p0 p1 q j) * Q.ofInt (27720 * (choose (12 - j) r : Int)) := Q.ofInt_mul _ _
          _ ≈ Q.ofInt (shiftedCoeff12 cs p0 p1 q j) * (Q.ofInt 27720 * Q.ofNat (choose (12 - j) r)) :=
              Q.mul_congr (Q.eqv_refl _) (Q.ofInt_mul _ _)
          _ ≈ (Q.ofInt (shiftedCoeff12 cs p0 p1 q j) * Q.ofInt 27720) * Q.ofNat (choose (12 - j) r) :=
              Q.eqv_symm (Q.mul_assoc _ _ _)
          _ ≈ (Q.ofInt 27720 * Q.ofInt (shiftedCoeff12 cs p0 p1 q j)) * Q.ofNat (choose (12 - j) r) :=
              Q.mul_congr (Q.mul_comm _ _) (Q.eqv_refl _)
      calc (Q.ofInt 27720 * (Q.ofInt (shiftedCoeff12 cs p0 p1 q j) * Q.pow t j)) *
           (Q.ofNat (choose (12 - j) r) * Q.pow t r * Q.pow (Q.one - t) (12 - (j + r)))
          ≈ ((Q.ofInt 27720 * Q.ofInt (shiftedCoeff12 cs p0 p1 q j)) * Q.pow t j) *
            ((Q.ofNat (choose (12 - j) r) * Q.pow t r) * Q.pow (Q.one - t) (12 - (j + r))) :=
            Q.mul_congr (Q.eqv_symm (Q.mul_assoc _ _ _)) (Q.eqv_refl _)
        _ ≈ (((Q.ofInt 27720 * Q.ofInt (shiftedCoeff12 cs p0 p1 q j)) * Q.pow t j) *
             (Q.ofNat (choose (12 - j) r) * Q.pow t r)) * Q.pow (Q.one - t) (12 - (j + r)) :=
            Q.eqv_symm (Q.mul_assoc _ _ _)
        _ ≈ (((Q.ofInt 27720 * Q.ofInt (shiftedCoeff12 cs p0 p1 q j)) * Q.ofNat (choose (12 - j) r)) *
             (Q.pow t j * Q.pow t r)) * Q.pow (Q.one - t) (12 - (j + r)) := by
            apply Q.mul_congr _ (Q.eqv_refl _)
            calc ((Q.ofInt 27720 * Q.ofInt (shiftedCoeff12 cs p0 p1 q j)) * Q.pow t j) *
                 (Q.ofNat (choose (12 - j) r) * Q.pow t r)
                ≈ (Q.ofInt 27720 * Q.ofInt (shiftedCoeff12 cs p0 p1 q j)) *
                  (Q.pow t j * (Q.ofNat (choose (12 - j) r) * Q.pow t r)) := Q.mul_assoc _ _ _
              _ ≈ (Q.ofInt 27720 * Q.ofInt (shiftedCoeff12 cs p0 p1 q j)) *
                  ((Q.pow t j * Q.ofNat (choose (12 - j) r)) * Q.pow t r) :=
                  Q.mul_congr (Q.eqv_refl _) (Q.eqv_symm (Q.mul_assoc _ _ _))
              _ ≈ (Q.ofInt 27720 * Q.ofInt (shiftedCoeff12 cs p0 p1 q j)) *
                  ((Q.ofNat (choose (12 - j) r) * Q.pow t j) * Q.pow t r) :=
                  Q.mul_congr (Q.eqv_refl _) (Q.mul_congr (Q.mul_comm _ _) (Q.eqv_refl _))
              _ ≈ (Q.ofInt 27720 * Q.ofInt (shiftedCoeff12 cs p0 p1 q j)) *
                  (Q.ofNat (choose (12 - j) r) * (Q.pow t j * Q.pow t r)) :=
                  Q.mul_congr (Q.eqv_refl _) (Q.mul_assoc _ _ _)
              _ ≈ ((Q.ofInt 27720 * Q.ofInt (shiftedCoeff12 cs p0 p1 q j)) * Q.ofNat (choose (12 - j) r)) *
                  (Q.pow t j * Q.pow t r) := Q.eqv_symm (Q.mul_assoc _ _ _)
        _ ≈ Q.ofInt (shiftedCoeff12 cs p0 p1 q j * (27720 * choose (12 - j) r : Nat)) *
            Q.pow t (j + r) * Q.pow (Q.one - t) (12 - (j + r)) :=
            Q.mul_congr (Q.mul_congr (Q.eqv_symm hsc) (Q.eqv_symm (Q.pow_add t j r))) (Q.eqv_refl _)
    have hswap := sumFin_swap_upper 13 (fun j i =>
      Q.ofInt (shiftedCoeff12 cs p0 p1 q j * (27720 * choose (12 - j) (i - j) : Nat)) *
      Q.pow t i * Q.pow (Q.one - t) (12 - i))
    have h1' : sumFin 13 (fun j => sumFin (13 - j) (fun r =>
        Q.ofInt (shiftedCoeff12 cs p0 p1 q j * (27720 * choose (12 - j) r : Nat)) *
        Q.pow t (j + r) * Q.pow (Q.one - t) (12 - (j + r)))) ≈
        sumFin 13 (fun j => sumFin (13 - j) (fun r =>
        Q.ofInt (shiftedCoeff12 cs p0 p1 q j * (27720 * choose (12 - j) ((j + r) - j) : Nat)) *
        Q.pow t (j + r) * Q.pow (Q.one - t) (12 - (j + r)))) := by
      apply sumFin_congr; intro j hj; apply sumFin_congr; intro r hr
      rw [Nat.add_sub_cancel_left]; exact Q.eqv_refl _
    refine Q.eqv_trans h1 (Q.eqv_trans h1' (Q.eqv_trans hswap ?_))
    apply sumFin_congr
    intro i hi
    have hrow : sumFin (i + 1) (fun j =>
        Q.ofInt (shiftedCoeff12 cs p0 p1 q j * (27720 * choose (12 - j) (i - j) : Nat)) *
        Q.pow t i * Q.pow (Q.one - t) (12 - i)) ≈
        sumFin (i + 1) (fun j =>
        Q.ofInt (shiftedCoeff12 cs p0 p1 q j * (choose i j : Int) * ((27720 / choose 12 j : Nat) : Int)) *
        (Q.ofNat (choose 12 i) * Q.pow t i * Q.pow (Q.one - t) (12 - i))) := by
      apply sumFin_congr
      intro j hj
      have hji : j ≤ i := by omega
      have hsc := bern12_binom_scale i hi j hji
      rw [hsc, Int.natCast_mul, Int.natCast_mul]
      have hassoc : shiftedCoeff12 cs p0 p1 q j * ((choose i j : Int) * ((27720 / choose 12 j : Nat) : Int) * (choose 12 i : Int)) =
                    shiftedCoeff12 cs p0 p1 q j * (choose i j : Int) * ((27720 / choose 12 j : Nat) : Int) * (choose 12 i : Int) := by
        simp only [Int.mul_assoc]
      calc Q.ofInt (shiftedCoeff12 cs p0 p1 q j * ((choose i j : Int) * ((27720 / choose 12 j : Nat) : Int) * (choose 12 i : Int))) *
           Q.pow t i * Q.pow (Q.one - t) (12 - i)
          ≈ Q.ofInt (shiftedCoeff12 cs p0 p1 q j * (choose i j : Int) * ((27720 / choose 12 j : Nat) : Int) * (choose 12 i : Int)) *
            Q.pow t i * Q.pow (Q.one - t) (12 - i) := by
            rw [hassoc]; exact Q.eqv_refl _
        _ ≈ (Q.ofInt (shiftedCoeff12 cs p0 p1 q j * (choose i j : Int) * ((27720 / choose 12 j : Nat) : Int)) * Q.ofNat (choose 12 i)) *
            Q.pow t i * Q.pow (Q.one - t) (12 - i) :=
            Q.mul_congr (Q.mul_congr (Q.ofInt_mul _ _) (Q.eqv_refl _)) (Q.eqv_refl _)
        _ ≈ (Q.ofInt (shiftedCoeff12 cs p0 p1 q j * (choose i j : Int) * ((27720 / choose 12 j : Nat) : Int)) *
             (Q.ofNat (choose 12 i) * Q.pow t i)) * Q.pow (Q.one - t) (12 - i) :=
            Q.mul_congr (Q.mul_assoc _ _ _) (Q.eqv_refl _)
        _ ≈ Q.ofInt (shiftedCoeff12 cs p0 p1 q j * (choose i j : Int) * ((27720 / choose 12 j : Nat) : Int)) *
            (Q.ofNat (choose 12 i) * Q.pow t i * Q.pow (Q.one - t) (12 - i)) :=
            Q.mul_assoc _ _ _
    refine Q.eqv_trans hrow ?_
    calc sumFin (i + 1) (fun j =>
           Q.ofInt (shiftedCoeff12 cs p0 p1 q j * (choose i j : Int) * ((27720 / choose 12 j : Nat) : Int)) *
           (Q.ofNat (choose 12 i) * Q.pow t i * Q.pow (Q.one - t) (12 - i)))
        ≈ sumFin (i + 1) (fun j => Q.ofInt (shiftedCoeff12 cs p0 p1 q j * (choose i j : Int) * ((27720 / choose 12 j : Nat) : Int))) *
          (Q.ofNat (choose 12 i) * Q.pow t i * Q.pow (Q.one - t) (12 - i)) :=
          Q.eqv_symm (sumFin_mul_right _ (i + 1) _)
      _ ≈ Q.ofInt (bernCoeff12 cs p0 p1 q i) * (Q.ofNat (choose 12 i) * Q.pow t i * Q.pow (Q.one - t) (12 - i)) :=
          Q.mul_congr (Q.eqv_symm (ofInt_sumInt (i + 1) _)) (Q.eqv_refl _)
      _ ≈ (Q.ofInt (bernCoeff12 cs p0 p1 q i) * (Q.ofNat (choose 12 i) * Q.pow t i)) * Q.pow (Q.one - t) (12 - i) :=
          Q.eqv_symm (Q.mul_assoc _ _ _)
      _ ≈ (Q.ofInt (bernCoeff12 cs p0 p1 q i) * Q.ofNat (choose 12 i) * Q.pow t i) * Q.pow (Q.one - t) (12 - i) :=
          Q.mul_congr (Q.eqv_symm (Q.mul_assoc _ _ _)) (Q.eqv_refl _)
  -- Step 3: Every Bernstein term is >= 0, so (27720 * q^12) * evalPoly12 cs s >= 0 => evalPoly12 cs s >= 0!
  have hrhs_nonneg : Q.zero ≤ sumFin 13 (fun i =>
      Q.ofInt (bernCoeff12 cs p0 p1 q i) * Q.ofNat (choose 12 i) * Q.pow t i * Q.pow (Q.one - t) (12 - i)) := by
    apply sumFin_nonneg
    intro i hi
    have hb : Q.zero ≤ Q.ofInt (bernCoeff12 cs p0 p1 q i) := by
      rw [Q.nonneg_iff]; exact hbern i hi
    have hc : Q.zero ≤ Q.ofNat (choose 12 i) := by
      rw [Q.nonneg_iff]; exact Int.natCast_nonneg _
    exact Q.mul_nonneg (Q.mul_nonneg (Q.mul_nonneg hb hc) (Q.pow_nonneg ht0 i)) (Q.pow_nonneg h1mt (12 - i))
  have hprod_nonneg : Q.zero ≤ (Q.ofInt 27720 * Q.pow qQ 12) * evalPoly12 cs s := by
    have heq : (Q.ofInt 27720 * Q.pow qQ 12) * evalPoly12 cs s ≈
        sumFin 13 (fun i => Q.ofInt (bernCoeff12 cs p0 p1 q i) * Q.ofNat (choose 12 i) * Q.pow t i * Q.pow (Q.one - t) (12 - i)) :=
      Q.eqv_trans (Q.mul_assoc (Q.ofInt 27720) (Q.pow qQ 12) (evalPoly12 cs s))
        (Q.eqv_trans (Q.mul_congr (Q.eqv_refl _) hshift) hbern_id)
    exact Q.le_trans hrhs_nonneg (Q.le_of_eqv (Q.eqv_symm heq))
  have hpos : Q.zero < Q.ofInt 27720 * Q.pow qQ 12 :=
    Q.mul_pos (by decide) (Q.pow_pos hqQ 12)
  exact Q.nonneg_of_mul_pos_left hpos hprod_nonneg

private theorem all_range_bern {cs : List Int} {p0 p1 q : Int}
    (h : (List.range 13).all (fun i => decide (0 ≤ bernCoeff12 cs p0 p1 q i)) = true) :
    ∀ i, i < 13 → 0 ≤ bernCoeff12 cs p0 p1 q i := by
  intro i hi
  have hmem : i ∈ List.range 13 := List.mem_range.mpr hi
  have hd : decide (0 ≤ bernCoeff12 cs p0 p1 q i) = true := List.all_eq_true.mp h i hmem
  exact of_decide_eq_true hd

def checkBern12PartitionNonEmpty (cs : List Int) (lo hi : Q) : List (Int × Int × Int) → Bool
  | [] => false
  | [(p0, p1, q)] =>
    if hq : 0 < q then
      let s0 : Q := ⟨p0, q, hq⟩
      let s1 : Q := ⟨p1, q, hq⟩
      decide (lo ≈ s0) && decide (s1 ≈ hi) && checkBern12Interval cs p0 p1 q
    else
      false
  | (p0, p1, q) :: rest =>
    if hq : 0 < q then
      let s0 : Q := ⟨p0, q, hq⟩
      let s1 : Q := ⟨p1, q, hq⟩
      decide (lo ≈ s0) && checkBern12Interval cs p0 p1 q && checkBern12PartitionNonEmpty cs s1 hi rest
    else
      false

theorem bernstein12_partition_nonneg (cs : List Int) (lo hi : Q) (splits : List (Int × Int × Int))
    (hchk : checkBern12PartitionNonEmpty cs lo hi splits = true) :
    ∀ s : Q, lo ≤ s → s ≤ hi → Q.zero ≤ evalPoly12 cs s := by
  induction splits generalizing lo with
  | nil =>
    simp [checkBern12PartitionNonEmpty] at hchk
  | cons hd rest ih =>
    rcases hd with ⟨p0, p1, q⟩
    cases rest with
    | nil =>
      simp only [checkBern12PartitionNonEmpty] at hchk
      split at hchk
      · rename_i hq
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hchk
        rcases hchk with ⟨⟨hlo0, hhi1⟩, hbi⟩
        simp only [checkBern12Interval, Bool.and_eq_true, decide_eq_true_eq] at hbi
        rcases hbi with ⟨⟨_, hord⟩, hall⟩
        intro s hlo hhi
        exact bernstein12_interval_nonneg cs p0 p1 q hq hord (all_range_bern hall) s
          (Q.le_trans (Q.le_of_eqv (Q.eqv_symm hlo0)) hlo)
          (Q.le_trans hhi (Q.le_of_eqv (Q.eqv_symm hhi1)))
      · simp at hchk
    | cons hd2 rest2 =>
      simp only [checkBern12PartitionNonEmpty] at hchk
      split at hchk
      · rename_i hq
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hchk
        rcases hchk with ⟨⟨hlo0, hbi⟩, hrest⟩
        simp only [checkBern12Interval, Bool.and_eq_true, decide_eq_true_eq] at hbi
        rcases hbi with ⟨⟨_, hord⟩, hall⟩
        intro s hlo hhi
        let s1 : Q := ⟨p1, q, hq⟩
        cases Q.le_total s s1 with
        | inl hle =>
          exact bernstein12_interval_nonneg cs p0 p1 q hq hord (all_range_bern hall) s
            (Q.le_trans (Q.le_of_eqv (Q.eqv_symm hlo0)) hlo) hle
        | inr hge =>
          exact ih s1 hrest s hge hhi
      · simp at hchk



-- ============================================================================
-- SECTION 3: PROPOSITION 1 CORE ALGEBRAIC INDUCTION ENGINE (EXACT OVER `Q`)
-- ============================================================================

namespace Q

theorem neg_congr {a b : Q} (h : a ≈ b) : -a ≈ -b := by
  show (-a.num) * b.den = (-b.num) * a.den
  rw [Int.neg_mul, Int.neg_mul, h]

theorem sub_congr {a1 a2 b1 b2 : Q} (ha : a1 ≈ a2) (hb : b1 ≈ b2) : a1 - b1 ≈ a2 - b2 :=
  add_congr ha (neg_congr hb)

theorem sub_eq_add_neg (a b : Q) : a - b = a + (-b) := rfl

theorem mul_neg (a b : Q) : a * (-b) ≈ -(a * b) := by
  show (a.num * (-b.num)) * (a.den * b.den) = (-(a.num * b.num)) * (a.den * b.den)
  rw [Int.mul_neg]

theorem neg_mul (a b : Q) : (-a) * b ≈ -(a * b) := by
  show ((-a.num) * b.num) * (a.den * b.den) = (-(a.num * b.num)) * (a.den * b.den)
  rw [Int.neg_mul]

theorem mul_sub (a b c : Q) : a * (b - c) ≈ a * b - a * c :=
  eqv_trans (mul_add a b (-c)) (add_congr (eqv_refl _) (mul_neg a c))

theorem sub_mul (a b c : Q) : (a - b) * c ≈ a * c - b * c :=
  eqv_trans (add_mul a (-b) c) (add_congr (eqv_refl _) (neg_mul b c))

theorem add_neg_self (a : Q) : a + (-a) ≈ zero := by
  show (a.num * a.den + (-a.num) * a.den) * 1 = 0 * (a.den * a.den)
  rw [Int.neg_mul]; omega

theorem sub_self (a : Q) : a - a ≈ zero := add_neg_self a

theorem neg_add (a b : Q) : -(a + b) ≈ (-a) + (-b) := by
  show (-(a.num * b.den + b.num * a.den)) * (a.den * b.den) =
       ((-a.num) * b.den + (-b.num) * a.den) * (a.den * b.den)
  rw [Int.neg_mul a.num b.den, Int.neg_mul b.num a.den, Int.neg_add]

theorem neg_neg (a : Q) : -(-a) ≈ a := by
  show (-(-a.num)) * a.den = a.num * a.den
  rw [Int.neg_neg]

theorem add_le_add_left {a b : Q} (c : Q) (h : a ≤ b) : c + a ≤ c + b :=
  add_le_add (le_refl c) h

theorem add_le_add_right {a b : Q} (c : Q) (h : a ≤ b) : a + c ≤ b + c :=
  add_le_add h (le_refl c)

theorem le_of_sub_nonneg {a b : Q} (h : zero ≤ b - a) : a ≤ b := by
  rw [nonneg_iff] at h
  show a.num * b.den ≤ b.num * a.den
  have h' : 0 ≤ b.num * a.den + (-a.num) * b.den := h
  rw [Int.neg_mul] at h'
  omega

theorem sub_pos_of_lt {a b : Q} (h : a < b) : zero < b - a := by
  rw [pos_iff]
  have h' : a.num * b.den < b.num * a.den := h
  show 0 < b.num * a.den + (-a.num) * b.den
  rw [Int.neg_mul]; omega

theorem add_lt_add_of_le_of_lt {a1 a2 b1 b2 : Q} (ha : a1 ≤ a2) (hb : b1 < b2) :
    a1 + b1 < a2 + b2 := by
  show (a1.num * b1.den + b1.num * a1.den) * (a2.den * b2.den) <
       (a2.num * b2.den + b2.num * a2.den) * (a1.den * b1.den)
  rw [Int.add_mul, Int.add_mul]
  have h1 : a1.num * b1.den * (a2.den * b2.den) ≤ a2.num * b2.den * (a1.den * b1.den) := by
    have p1 : 0 ≤ b1.den * b2.den := Int.le_of_lt (Int.mul_pos b1.den_pos b2.den_pos)
    have h := Int.mul_le_mul_of_nonneg_right ha p1
    have l1 : a1.num * b1.den * (a2.den * b2.den) = (a1.num * a2.den) * (b1.den * b2.den) := by
      rw [Int.mul_assoc, ← Int.mul_assoc b1.den a2.den b2.den, Int.mul_comm b1.den a2.den,
          Int.mul_assoc a2.den b1.den b2.den, ← Int.mul_assoc]
    have r1 : a2.num * b2.den * (a1.den * b1.den) = (a2.num * a1.den) * (b1.den * b2.den) := by
      rw [Int.mul_assoc, Int.mul_comm a1.den b1.den, ← Int.mul_assoc b2.den b1.den a1.den,
          Int.mul_comm (b2.den * b1.den) a1.den, Int.mul_comm b2.den b1.den, ← Int.mul_assoc]
    rw [l1, r1]; exact h
  have h2 : b1.num * a1.den * (a2.den * b2.den) < b2.num * a2.den * (a1.den * b1.den) := by
    have p2 : 0 < a1.den * a2.den := Int.mul_pos a1.den_pos a2.den_pos
    have h := Int.mul_lt_mul_of_pos_right hb p2
    have l2 : b1.num * a1.den * (a2.den * b2.den) = (b1.num * b2.den) * (a1.den * a2.den) := by
      rw [Int.mul_assoc, Int.mul_comm a2.den b2.den, ← Int.mul_assoc a1.den b2.den a2.den,
          Int.mul_comm a1.den b2.den, Int.mul_assoc b2.den a1.den a2.den, ← Int.mul_assoc]
    have r2 : b2.num * a2.den * (a1.den * b1.den) = (b2.num * b1.den) * (a1.den * a2.den) := by
      rw [Int.mul_assoc, Int.mul_comm a1.den b1.den, ← Int.mul_assoc a2.den b1.den a1.den,
          Int.mul_comm a2.den b1.den, Int.mul_assoc b1.den a2.den a1.den,
          Int.mul_comm a2.den a1.den, ← Int.mul_assoc]
    rw [l2, r2]; exact h
  omega

theorem add_lt_add_of_lt_of_le {a1 a2 b1 b2 : Q} (ha : a1 < a2) (hb : b1 ≤ b2) :
    a1 + b1 < a2 + b2 :=
  lt_of_le_of_lt (le_of_eqv (add_comm a1 b1))
    (lt_of_lt_of_le (add_lt_add_of_le_of_lt hb ha) (le_of_eqv (add_comm b2 a2)))

theorem sub_add_sub_cancel (a b c : Q) : (a - b) + (b - c) ≈ a - c := by
  calc (a + (-b)) + (b + (-c))
      ≈ a + ((-b) + (b + (-c))) := add_assoc _ _ _
    _ ≈ a + (((-b) + b) + (-c)) := add_congr (eqv_refl _) (eqv_symm (add_assoc _ _ _))
    _ ≈ a + ((b + (-b)) + (-c)) := add_congr (eqv_refl _) (add_congr (add_comm _ _) (eqv_refl _))
    _ ≈ a + (zero + (-c)) := add_congr (eqv_refl _) (add_congr (add_neg_self b) (eqv_refl _))
    _ ≈ a + (-c) := add_congr (eqv_refl _) (zero_add (-c))

end Q

private theorem quad_diff_identity (alpha x y : Q) :
    (Q.ofInt 2 + x) * (Q.one - alpha * x) - (Q.ofInt 2 + y) * (Q.one - alpha * y) ≈
    (x - y) * ((Q.one - Q.ofInt 2 * alpha) - alpha * (x + y)) := by
  have hexp : ∀ z : Q, (Q.ofInt 2 + z) * (Q.one - alpha * z) ≈
      Q.ofInt 2 + (Q.one - Q.ofInt 2 * alpha) * z - alpha * (z * z) := by
    intro z
    calc (Q.ofInt 2 + z) * (Q.one - alpha * z)
        ≈ Q.ofInt 2 * (Q.one - alpha * z) + z * (Q.one - alpha * z) := Q.add_mul _ _ _
      _ ≈ (Q.ofInt 2 * Q.one - Q.ofInt 2 * (alpha * z)) + (z * Q.one - z * (alpha * z)) :=
          Q.add_congr (Q.mul_sub _ _ _) (Q.mul_sub _ _ _)
      _ ≈ (Q.ofInt 2 - (Q.ofInt 2 * alpha) * z) + (z - alpha * (z * z)) := by
          apply Q.add_congr
          · exact Q.sub_congr (Q.mul_one _) (Q.eqv_symm (Q.mul_assoc _ _ _))
          · refine Q.sub_congr (Q.mul_one _) ?_
            calc z * (alpha * z) ≈ (z * alpha) * z := Q.eqv_symm (Q.mul_assoc _ _ _)
              _ ≈ (alpha * z) * z := Q.mul_congr (Q.mul_comm _ _) (Q.eqv_refl _)
              _ ≈ alpha * (z * z) := Q.mul_assoc _ _ _
      _ ≈ (Q.ofInt 2 + (-(Q.ofInt 2 * alpha * z))) + (z + (-(alpha * (z * z)))) := Q.eqv_refl _
      _ ≈ ((Q.ofInt 2 + (-(Q.ofInt 2 * alpha * z))) + z) + (-(alpha * (z * z))) := Q.eqv_symm (Q.add_assoc _ _ _)
      _ ≈ (Q.ofInt 2 + ((-(Q.ofInt 2 * alpha * z)) + z)) + (-(alpha * (z * z))) :=
          Q.add_congr (Q.add_assoc _ _ _) (Q.eqv_refl _)
      _ ≈ (Q.ofInt 2 + (z + (-(Q.ofInt 2 * alpha * z)))) + (-(alpha * (z * z))) :=
          Q.add_congr (Q.add_congr (Q.eqv_refl _) (Q.add_comm _ _)) (Q.eqv_refl _)
      _ ≈ (Q.ofInt 2 + (Q.one - Q.ofInt 2 * alpha) * z) - alpha * (z * z) := by
          apply Q.sub_congr _ (Q.eqv_refl _)
          apply Q.add_congr (Q.eqv_refl _)
          calc z - (Q.ofInt 2 * alpha) * z
              ≈ Q.one * z - (Q.ofInt 2 * alpha) * z := Q.sub_congr (Q.eqv_symm (Q.one_mul z)) (Q.eqv_refl _)
            _ ≈ (Q.one - Q.ofInt 2 * alpha) * z := Q.eqv_symm (Q.sub_mul _ _ _)
  have hsq : x * x - y * y ≈ (x - y) * (x + y) := Q.eqv_symm <| by
    calc (x - y) * (x + y)
        ≈ (x - y) * x + (x - y) * y := Q.mul_add _ _ _
      _ ≈ (x * x - y * x) + (x * y - y * y) := Q.add_congr (Q.sub_mul _ _ _) (Q.sub_mul _ _ _)
      _ ≈ (x * x - x * y) + (x * y - y * y) := Q.add_congr (Q.sub_congr (Q.eqv_refl _) (Q.mul_comm y x)) (Q.eqv_refl _)
      _ ≈ x * x - y * y := Q.sub_add_sub_cancel _ _ _
  let c1 := Q.one - Q.ofInt 2 * alpha
  calc (Q.ofInt 2 + x) * (Q.one - alpha * x) - (Q.ofInt 2 + y) * (Q.one - alpha * y)
      ≈ (Q.ofInt 2 + c1 * x - alpha * (x * x)) - (Q.ofInt 2 + c1 * y - alpha * (y * y)) :=
        Q.sub_congr (hexp x) (hexp y)
    _ ≈ (Q.ofInt 2 + c1 * x + (-(alpha * (x * x)))) + ((-(Q.ofInt 2 + c1 * y)) + (-(-(alpha * (y * y))))) :=
        Q.add_congr (Q.eqv_refl _) (Q.neg_add _ _)
    _ ≈ ((Q.ofInt 2 + c1 * x) + (-(Q.ofInt 2 + c1 * y))) + ((-(alpha * (x * x))) + alpha * (y * y)) := by
        have hnn := Q.neg_neg (alpha * (y * y))
        calc ((Q.ofInt 2 + c1 * x) + (-(alpha * (x * x)))) + ((-(Q.ofInt 2 + c1 * y)) + (-(-(alpha * (y * y)))))
            ≈ ((Q.ofInt 2 + c1 * x) + (-(alpha * (x * x)))) + ((-(Q.ofInt 2 + c1 * y)) + alpha * (y * y)) :=
              Q.add_congr (Q.eqv_refl _) (Q.add_congr (Q.eqv_refl _) hnn)
          _ ≈ (Q.ofInt 2 + c1 * x) + ((-(alpha * (x * x))) + ((-(Q.ofInt 2 + c1 * y)) + alpha * (y * y))) := Q.add_assoc _ _ _
          _ ≈ (Q.ofInt 2 + c1 * x) + (((-(alpha * (x * x))) + (-(Q.ofInt 2 + c1 * y))) + alpha * (y * y)) :=
              Q.add_congr (Q.eqv_refl _) (Q.eqv_symm (Q.add_assoc _ _ _))
          _ ≈ (Q.ofInt 2 + c1 * x) + (((-(Q.ofInt 2 + c1 * y)) + (-(alpha * (x * x)))) + alpha * (y * y)) :=
              Q.add_congr (Q.eqv_refl _) (Q.add_congr (Q.add_comm _ _) (Q.eqv_refl _))
          _ ≈ (Q.ofInt 2 + c1 * x) + ((-(Q.ofInt 2 + c1 * y)) + ((-(alpha * (x * x))) + alpha * (y * y))) :=
              Q.add_congr (Q.eqv_refl _) (Q.add_assoc _ _ _)
          _ ≈ ((Q.ofInt 2 + c1 * x) + (-(Q.ofInt 2 + c1 * y))) + ((-(alpha * (x * x))) + alpha * (y * y)) :=
              Q.eqv_symm (Q.add_assoc _ _ _)
    _ ≈ c1 * (x - y) - alpha * (x * x - y * y) := by
        apply Q.add_congr
        · calc (Q.ofInt 2 + c1 * x) + (-(Q.ofInt 2 + c1 * y))
              ≈ (Q.ofInt 2 + c1 * x) + ((-Q.ofInt 2) + (-(c1 * y))) := Q.add_congr (Q.eqv_refl _) (Q.neg_add _ _)
            _ ≈ Q.ofInt 2 + (c1 * x + ((-Q.ofInt 2) + (-(c1 * y)))) := Q.add_assoc _ _ _
            _ ≈ Q.ofInt 2 + ((c1 * x + (-Q.ofInt 2)) + (-(c1 * y))) := Q.add_congr (Q.eqv_refl _) (Q.eqv_symm (Q.add_assoc _ _ _))
            _ ≈ Q.ofInt 2 + (((-Q.ofInt 2) + c1 * x) + (-(c1 * y))) := Q.add_congr (Q.eqv_refl _) (Q.add_congr (Q.add_comm _ _) (Q.eqv_refl _))
            _ ≈ Q.ofInt 2 + ((-Q.ofInt 2) + (c1 * x + (-(c1 * y)))) := Q.add_congr (Q.eqv_refl _) (Q.add_assoc _ _ _)
            _ ≈ (Q.ofInt 2 + (-Q.ofInt 2)) + (c1 * x - c1 * y) := Q.eqv_symm (Q.add_assoc _ _ _)
            _ ≈ Q.zero + (c1 * x - c1 * y) := Q.add_congr (Q.add_neg_self _) (Q.eqv_refl _)
            _ ≈ c1 * x - c1 * y := Q.zero_add _
            _ ≈ c1 * (x - y) := Q.eqv_symm (Q.mul_sub c1 x y)
        · calc (-(alpha * (x * x))) + alpha * (y * y)
              ≈ (-(alpha * (x * x))) + (-(-(alpha * (y * y)))) := Q.add_congr (Q.eqv_refl _) (Q.eqv_symm (Q.neg_neg _))
            _ ≈ -(alpha * (x * x) - alpha * (y * y)) := Q.eqv_symm (Q.neg_add _ _)
            _ ≈ -(alpha * (x * x - y * y)) := Q.neg_congr (Q.eqv_symm (Q.mul_sub alpha (x * x) (y * y)))
    _ ≈ (x - y) * c1 - (x - y) * (alpha * (x + y)) := by
        apply Q.sub_congr (Q.mul_comm c1 (x - y))
        calc alpha * (x * x - y * y)
            ≈ alpha * ((x - y) * (x + y)) := Q.mul_congr (Q.eqv_refl _) hsq
          _ ≈ (alpha * (x - y)) * (x + y) := Q.eqv_symm (Q.mul_assoc _ _ _)
          _ ≈ ((x - y) * alpha) * (x + y) := Q.mul_congr (Q.mul_comm _ _) (Q.eqv_refl _)
          _ ≈ (x - y) * (alpha * (x + y)) := Q.mul_assoc _ _ _
    _ ≈ (x - y) * (c1 - alpha * (x + y)) := Q.eqv_symm (Q.mul_sub _ _ _)

/-- Coupled Endpoint Concavity Lemma (`2612.13118` Lemma 2):
    For any `0 <= c_lo <= c <= c_hi` and any `alpha : Q` (both positive and negative),
    `(2 + c)(1 - alpha * c)` is bounded below by at least one endpoint value. -/
theorem coupled_endpoint_concavity (c_lo c c_hi alpha : Q)
    (h0 : Q.zero ≤ c_lo) (h1 : c_lo ≤ c) (h2 : c ≤ c_hi) :
    (Q.ofInt 2 + c_lo) * (Q.one - alpha * c_lo) ≤ (Q.ofInt 2 + c) * (Q.one - alpha * c) ∨
    (Q.ofInt 2 + c_hi) * (Q.one - alpha * c_hi) ≤ (Q.ofInt 2 + c) * (Q.one - alpha * c) := by
  let f := fun x : Q => (Q.ofInt 2 + x) * (Q.one - alpha * x)
  have h2pos : Q.zero ≤ Q.ofInt 2 := by decide
  cases Q.le_total Q.zero alpha with
  | inr halpha_nonpos =>
    left
    have hneg_alpha : Q.zero ≤ -alpha := by
      rw [Q.nonneg_iff]
      have ha : alpha.num * 1 ≤ 0 * alpha.den := halpha_nonpos
      show 0 ≤ -alpha.num
      omega
    have hc_nonneg : Q.zero ≤ c := Q.le_trans h0 h1
    have h2c_lo : Q.zero ≤ Q.ofInt 2 + c_lo :=
      Q.le_trans (Q.le_of_eqv (Q.eqv_symm (Q.add_zero Q.zero))) (Q.add_le_add h2pos h0)
    have hfactor1 : Q.ofInt 2 + c_lo ≤ Q.ofInt 2 + c := Q.add_le_add (Q.le_refl _) h1
    have hfactor2 : Q.one - alpha * c_lo ≤ Q.one - alpha * c := by
      have hmul : (-alpha) * c_lo ≤ (-alpha) * c := Q.mul_le_mul_of_nonneg_left hneg_alpha h1
      have heq1 : Q.one - alpha * c_lo ≈ Q.one + (-alpha) * c_lo :=
        Q.add_congr (Q.eqv_refl _) (Q.eqv_symm (Q.neg_mul alpha c_lo))
      have heq2 : Q.one - alpha * c ≈ Q.one + (-alpha) * c :=
        Q.add_congr (Q.eqv_refl _) (Q.eqv_symm (Q.neg_mul alpha c))
      exact Q.le_trans (Q.le_of_eqv heq1) (Q.le_trans (Q.add_le_add_left Q.one hmul) (Q.le_of_eqv (Q.eqv_symm heq2)))
    have h1mac : Q.zero ≤ Q.one - alpha * c := by
      have h01 : Q.zero ≤ Q.one := by decide
      have hprod : Q.zero ≤ (-alpha) * c := Q.mul_nonneg hneg_alpha hc_nonneg
      have heq2 : Q.one + (-alpha) * c ≈ Q.one - alpha * c :=
        Q.add_congr (Q.eqv_refl _) (Q.neg_mul alpha c)
      exact Q.le_trans (Q.le_of_eqv (Q.eqv_symm (Q.add_zero Q.zero)))
        (Q.le_trans (Q.add_le_add h01 hprod) (Q.le_of_eqv heq2))
    exact Q.le_trans (Q.mul_le_mul_of_nonneg_left h2c_lo hfactor2)
      (Q.mul_le_mul_of_nonneg_right h1mac hfactor1)
  | inl halpha_nonneg =>
    -- Case alpha >= 0: prove by contradiction from strict concavity identity!
    -- Specifically: (c_hi - c)*(f(c) - f(c_lo)) - (c - c_lo)*(f(c_hi) - f(c)) = alpha*(c_hi - c)*(c - c_lo)*(c_hi - c_lo) >= 0.
    cases Q.lt_or_ge (f c) (f c_lo) with
    | inr hfl => exact Or.inl hfl
    | inl hlt_lo =>
      cases Q.lt_or_ge (f c) (f c_hi) with
      | inr hfh => exact Or.inr hfh
      | inl hlt_hi =>
        -- Both f(c) < f(c_lo) and f(c) < f(c_hi) -> impossible!
        exfalso
        have hd1 : Q.zero ≤ c - c_lo := Q.sub_nonneg_of_le h1
        have hd2 : Q.zero ≤ c_hi - c := Q.sub_nonneg_of_le h2
        have hpos_lo : Q.zero < f c_lo - f c := Q.sub_pos_of_lt hlt_lo
        have hpos_hi : Q.zero < f c_hi - f c := Q.sub_pos_of_lt hlt_hi
        -- Show (c_hi - c) * (f c - f c_lo) + (c - c_lo) * (f c - f c_hi) ≈ alpha * ((c - c_lo) * (c_hi - c)) * (c_hi - c_lo)
        let d1 := c - c_lo
        let d2 := c_hi - c
        let c1 := Q.one - Q.ofInt 2 * alpha
        have hstep1 : d2 * (f c - f c_lo) ≈ (d1 * d2) * (c1 - alpha * (c + c_lo)) := by
          calc d2 * (f c - f c_lo)
              ≈ d2 * (d1 * (c1 - alpha * (c + c_lo))) := Q.mul_congr (Q.eqv_refl _) (quad_diff_identity alpha c c_lo)
            _ ≈ (d2 * d1) * (c1 - alpha * (c + c_lo)) := Q.eqv_symm (Q.mul_assoc _ _ _)
            _ ≈ (d1 * d2) * (c1 - alpha * (c + c_lo)) := Q.mul_congr (Q.mul_comm _ _) (Q.eqv_refl _)
        have hstep2 : d1 * (f c_hi - f c) ≈ (d1 * d2) * (c1 - alpha * (c_hi + c)) := by
          calc d1 * (f c_hi - f c)
              ≈ d1 * (d2 * (c1 - alpha * (c_hi + c))) := Q.mul_congr (Q.eqv_refl _) (quad_diff_identity alpha c_hi c)
            _ ≈ (d1 * d2) * (c1 - alpha * (c_hi + c)) := Q.eqv_symm (Q.mul_assoc _ _ _)
        have hcomb : d2 * (f c - f c_lo) - d1 * (f c_hi - f c) ≈
            (d1 * d2) * (alpha * (c_hi - c_lo)) := by
          calc d2 * (f c - f c_lo) - d1 * (f c_hi - f c)
              ≈ (d1 * d2) * (c1 - alpha * (c + c_lo)) - (d1 * d2) * (c1 - alpha * (c_hi + c)) :=
                Q.sub_congr hstep1 hstep2
            _ ≈ (d1 * d2) * ((c1 - alpha * (c + c_lo)) - (c1 - alpha * (c_hi + c))) :=
                Q.eqv_symm (Q.mul_sub _ _ _)
            _ ≈ (d1 * d2) * (alpha * (c_hi - c_lo)) := by
                apply Q.mul_congr (Q.eqv_refl _)
                calc (c1 - alpha * (c + c_lo)) - (c1 - alpha * (c_hi + c))
                    ≈ (c1 + (-(alpha * (c + c_lo)))) + ((-c1) + (-(-(alpha * (c_hi + c))))) :=
                      Q.add_congr (Q.eqv_refl _) (Q.neg_add _ _)
                  _ ≈ (c1 + (-(alpha * (c + c_lo)))) + ((-c1) + alpha * (c_hi + c)) :=
                      Q.add_congr (Q.eqv_refl _) (Q.add_congr (Q.eqv_refl _) (Q.neg_neg _))
                  _ ≈ (c1 + (-c1)) + ((-(alpha * (c + c_lo))) + alpha * (c_hi + c)) := by
                      calc (c1 + (-(alpha * (c + c_lo)))) + ((-c1) + alpha * (c_hi + c))
                          ≈ c1 + ((-(alpha * (c + c_lo))) + ((-c1) + alpha * (c_hi + c))) := Q.add_assoc _ _ _
                        _ ≈ c1 + (((-(alpha * (c + c_lo))) + (-c1)) + alpha * (c_hi + c)) :=
                            Q.add_congr (Q.eqv_refl _) (Q.eqv_symm (Q.add_assoc _ _ _))
                        _ ≈ c1 + (((-c1) + (-(alpha * (c + c_lo)))) + alpha * (c_hi + c)) :=
                            Q.add_congr (Q.eqv_refl _) (Q.add_congr (Q.add_comm _ _) (Q.eqv_refl _))
                        _ ≈ c1 + ((-c1) + ((-(alpha * (c + c_lo))) + alpha * (c_hi + c))) :=
                            Q.add_congr (Q.eqv_refl _) (Q.add_assoc _ _ _)
                        _ ≈ (c1 + (-c1)) + ((-(alpha * (c + c_lo))) + alpha * (c_hi + c)) :=
                            Q.eqv_symm (Q.add_assoc _ _ _)
                  _ ≈ Q.zero + (alpha * (c_hi + c) - alpha * (c + c_lo)) :=
                      Q.add_congr (Q.add_neg_self c1) (Q.add_comm _ _)
                  _ ≈ alpha * (c_hi + c) - alpha * (c + c_lo) := Q.zero_add _
                  _ ≈ alpha * ((c_hi + c) - (c + c_lo)) := Q.eqv_symm (Q.mul_sub _ _ _)
                  _ ≈ alpha * (c_hi - c_lo) := by
                      apply Q.mul_congr (Q.eqv_refl _)
                      calc (c_hi + c) + (-(c + c_lo))
                          ≈ (c_hi + c) + ((-c) + (-c_lo)) := Q.add_congr (Q.eqv_refl _) (Q.neg_add _ _)
                        _ ≈ c_hi + (c + ((-c) + (-c_lo))) := Q.add_assoc _ _ _
                        _ ≈ c_hi + ((c + (-c)) + (-c_lo)) := Q.add_congr (Q.eqv_refl _) (Q.eqv_symm (Q.add_assoc _ _ _))
                        _ ≈ c_hi + (Q.zero + (-c_lo)) := Q.add_congr (Q.eqv_refl _) (Q.add_congr (Q.add_neg_self c) (Q.eqv_refl _))
                        _ ≈ c_hi + (-c_lo) := Q.add_congr (Q.eqv_refl _) (Q.zero_add _)
        -- Notice d1 + d2 = c_hi - c_lo > 0 (since if d1 = 0 then c ≈ c_lo contradicting f c < f c_lo; if d2 = 0 then c ≈ c_hi!)
        have hpos_d1 : Q.zero < d1 := by
          cases Q.lt_or_ge Q.zero d1 with
          | inl h => exact h
          | inr hle =>
            -- d1 ≈ 0 => c ≈ c_lo => f c ≈ f c_lo, contradicting hlt_lo!
            have heq : c ≈ c_lo := by
              have hle1 : c_lo.num * c.den ≤ c.num * c_lo.den := h1
              have hle2 : (c.num * c_lo.den + (-c_lo.num) * c.den) * 1 ≤ 0 * (c.den * c_lo.den) := hle
              rw [Int.neg_mul] at hle2
              show c.num * c_lo.den = c_lo.num * c.den
              omega
            have hfeq : f c ≈ f c_lo :=
              Q.mul_congr (Q.add_congr (Q.eqv_refl _) heq)
                (Q.sub_congr (Q.eqv_refl _) (Q.mul_congr (Q.eqv_refl _) heq))
            exact (Q.lt_irrefl (f c) (Q.lt_of_lt_of_le hlt_lo (Q.le_of_eqv (Q.eqv_symm hfeq)))).elim
        have hpos_d2 : Q.zero < d2 := by
          cases Q.lt_or_ge Q.zero d2 with
          | inl h => exact h
          | inr hle =>
            have heq : c_hi ≈ c := by
              have hle1 : c.num * c_hi.den ≤ c_hi.num * c.den := h2
              have hle2 : (c_hi.num * c.den + (-c.num) * c_hi.den) * 1 ≤ 0 * (c_hi.den * c.den) := hle
              rw [Int.neg_mul] at hle2
              show c_hi.num * c.den = c.num * c_hi.den
              omega
            have hfeq : f c_hi ≈ f c :=
              Q.mul_congr (Q.add_congr (Q.eqv_refl _) heq)
                (Q.sub_congr (Q.eqv_refl _) (Q.mul_congr (Q.eqv_refl _) heq))
            exact (Q.lt_irrefl (f c) (Q.lt_of_lt_of_le hlt_hi (Q.le_of_eqv hfeq))).elim
        -- RHS >= 0 because alpha >= 0, d1 > 0, d2 > 0, c_hi - c_lo >= 0
        have hrhs : Q.zero ≤ (d1 * d2) * (alpha * (c_hi - c_lo)) :=
          Q.mul_nonneg (Q.mul_nonneg hd1 hd2) (Q.mul_nonneg halpha_nonneg (Q.sub_nonneg_of_le (Q.le_trans h1 h2)))
        -- LHS = -(d2 * (f c_lo - f c) + d1 * (f c_hi - f c)) < 0!
        have hneg_lhs : Q.zero < d2 * (f c_lo - f c) + d1 * (f c_hi - f c) := by
          have ht1 : Q.zero < d2 * (f c_lo - f c) := Q.mul_pos hpos_d2 hpos_lo
          have ht2 : Q.zero < d1 * (f c_hi - f c) := Q.mul_pos hpos_d1 hpos_hi
          exact Q.lt_of_le_of_lt (Q.le_of_eqv (Q.eqv_symm (Q.add_zero Q.zero)))
            (Q.add_lt_add_of_lt_of_le ht1 (Q.le_of_lt ht2))
        -- And (d2 * (f c - f c_lo) - d1 * (f c_hi - f c)) + (d2 * (f c_lo - f c) + d1 * (f c_hi - f c)) ≈ 0!
        have hsum0 : (d2 * (f c - f c_lo) - d1 * (f c_hi - f c)) + (d2 * (f c_lo - f c) + d1 * (f c_hi - f c)) ≈ Q.zero := by
          have h12 : d2 * (f c - f c_lo) + d2 * (f c_lo - f c) ≈ Q.zero := by
            calc d2 * (f c - f c_lo) + d2 * (f c_lo - f c)
                ≈ d2 * ((f c - f c_lo) + (f c_lo - f c)) := Q.eqv_symm (Q.mul_add _ _ _)
              _ ≈ d2 * (f c - f c) := Q.mul_congr (Q.eqv_refl _) (Q.sub_add_sub_cancel _ _ _)
              _ ≈ d2 * Q.zero := Q.mul_congr (Q.eqv_refl _) (Q.sub_self _)
              _ ≈ Q.zero := Q.mul_zero _
          calc (d2 * (f c - f c_lo) + (-(d1 * (f c_hi - f c)))) + (d2 * (f c_lo - f c) + d1 * (f c_hi - f c))
              ≈ d2 * (f c - f c_lo) + ((-(d1 * (f c_hi - f c))) + (d2 * (f c_lo - f c) + d1 * (f c_hi - f c))) := Q.add_assoc _ _ _
            _ ≈ d2 * (f c - f c_lo) + ((-(d1 * (f c_hi - f c))) + (d1 * (f c_hi - f c) + d2 * (f c_lo - f c))) :=
                Q.add_congr (Q.eqv_refl _) (Q.add_congr (Q.eqv_refl _) (Q.add_comm _ _))
            _ ≈ d2 * (f c - f c_lo) + (((-(d1 * (f c_hi - f c))) + d1 * (f c_hi - f c)) + d2 * (f c_lo - f c)) :=
                Q.add_congr (Q.eqv_refl _) (Q.eqv_symm (Q.add_assoc _ _ _))
            _ ≈ d2 * (f c - f c_lo) + (Q.zero + d2 * (f c_lo - f c)) :=
                Q.add_congr (Q.eqv_refl _) (Q.add_congr (Q.eqv_trans (Q.add_comm _ _) (Q.add_neg_self _)) (Q.eqv_refl _))
            _ ≈ d2 * (f c - f c_lo) + d2 * (f c_lo - f c) :=
                Q.add_congr (Q.eqv_refl _) (Q.zero_add _)
            _ ≈ Q.zero := h12
        have hlhs_ge : Q.zero ≤ d2 * (f c - f c_lo) - d1 * (f c_hi - f c) :=
          Q.le_trans hrhs (Q.le_of_eqv (Q.eqv_symm hcomb))
        have hcontra : Q.zero < Q.zero :=
          Q.lt_of_lt_of_le
            (Q.lt_of_le_of_lt (Q.le_of_eqv (Q.eqv_symm (Q.add_zero Q.zero))) (Q.add_lt_add_of_le_of_lt hlhs_ge hneg_lhs))
            (Q.le_of_eqv hsum0)
        exact Q.lt_irrefl Q.zero hcontra

/-- Proposition 1 Quadratic Closure Step (`2612.13118` Proposition 1):
    If `e >= 0`, `Q_val >= 0`, `eta > 0`, `e * (Q_val + eta * e) >= kappa * xi^2`,
    `Q_val ≈ B_m - x^2 * A + (2*phi - 1) * x * C`, `xi ≈ x * (1 - k * C)`,
    and the closure inequality holds:
      `A * (B_m + (2*phi - 1)*x*C + (eta - 1)*x^2*A) <= kappa * (1 - k*C)^2`,
    then `e >= x^2 * A` (for ALL `A : Q`, positive or negative!). -/
theorem prop1_quadratic_closure_step
    (e Q_val eta kappa xi B_m A C phi k x : Q)
    (he : Q.zero ≤ e) (hQ : Q.zero ≤ Q_val) (heta : Q.zero < eta)
    (hpair : kappa * (xi * xi) ≤ e * (Q_val + eta * e))
    (hQ_def : Q_val ≈ B_m - (x * x) * A + (Q.ofInt 2 * phi - Q.one) * x * C)
    (hxi_def : xi ≈ x * (Q.one - k * C))
    (hclos : A * (B_m + (Q.ofInt 2 * phi - Q.one) * x * C + (eta - Q.one) * ((x * x) * A)) ≤
             kappa * ((Q.one - k * C) * (Q.one - k * C))) :
    (x * x) * A ≤ e := by
  let x2A := (x * x) * A
  cases Q.lt_or_ge e x2A with
  | inr hge => exact hge
  | inl hlt =>
    exfalso
    have hx2A_pos : Q.zero < x2A := Q.lt_of_le_of_lt he hlt
    have he_lt_eta : eta * e < eta * x2A := Q.mul_lt_mul_of_pos_left heta hlt
    have hsum_lt : Q_val + eta * e < Q_val + eta * x2A := Q.add_lt_add_of_le_of_lt (Q.le_refl Q_val) he_lt_eta
    have hQeta_pos : Q.zero < Q_val + eta * x2A :=
      Q.lt_of_le_of_lt (Q.le_of_eqv (Q.eqv_symm (Q.add_zero Q.zero)))
        (Q.add_lt_add_of_le_of_lt hQ (Q.mul_pos heta hx2A_pos))
    -- e*(Q_val + eta*e) < x2A*(Q_val + eta*x2A)
    have hstrict : e * (Q_val + eta * e) < x2A * (Q_val + eta * x2A) :=
      Q.lt_of_le_of_lt
        (Q.mul_le_mul_of_nonneg_left he (Q.le_of_lt hsum_lt))
        (Q.mul_lt_mul_of_pos_right hQeta_pos hlt)
    -- Algebraic identity: Q_val + eta * x2A ≈ B_m + (2*phi - 1)*x*C + (eta - 1)*x2A
    have hQeta_eq : Q_val + eta * x2A ≈
        B_m + (Q.ofInt 2 * phi - Q.one) * x * C + (eta - Q.one) * x2A := by
      let L := (Q.ofInt 2 * phi - Q.one) * x * C
      calc Q_val + eta * x2A
          ≈ ((B_m + (-x2A)) + L) + eta * x2A := Q.add_congr hQ_def (Q.eqv_refl _)
        _ ≈ (B_m + ((-x2A) + L)) + eta * x2A := Q.add_congr (Q.add_assoc _ _ _) (Q.eqv_refl _)
        _ ≈ (B_m + (L + (-x2A))) + eta * x2A := Q.add_congr (Q.add_congr (Q.eqv_refl _) (Q.add_comm _ _)) (Q.eqv_refl _)
        _ ≈ ((B_m + L) + (-x2A)) + eta * x2A := Q.add_congr (Q.eqv_symm (Q.add_assoc _ _ _)) (Q.eqv_refl _)
        _ ≈ (B_m + L) + ((-x2A) + eta * x2A) := Q.add_assoc _ _ _
        _ ≈ (B_m + L) + (eta * x2A + (-x2A)) := Q.add_congr (Q.eqv_refl _) (Q.add_comm _ _)
        _ ≈ (B_m + L) + (eta * x2A - Q.one * x2A) := Q.add_congr (Q.eqv_refl _) (Q.sub_congr (Q.eqv_refl _) (Q.eqv_symm (Q.one_mul x2A)))
        _ ≈ (B_m + L) + (eta - Q.one) * x2A := Q.add_congr (Q.eqv_refl _) (Q.eqv_symm (Q.sub_mul eta Q.one x2A))
    -- Multiply closure inequality by x^2 >= 0:
    have hx2_nonneg : Q.zero ≤ x * x := Q.sq_nonneg x
    have hclos_x2 : x2A * (Q_val + eta * x2A) ≤ kappa * (xi * xi) := by
      have hmul := Q.mul_le_mul_of_nonneg_left hx2_nonneg hclos
      have hlhs : x2A * (Q_val + eta * x2A) ≈
          (x * x) * (A * (B_m + (Q.ofInt 2 * phi - Q.one) * x * C + (eta - Q.one) * x2A)) :=
        Q.eqv_trans (Q.mul_assoc (x * x) A _) (Q.mul_congr (Q.eqv_refl _) (Q.mul_congr (Q.eqv_refl _) hQeta_eq))
      have hrhs : (x * x) * (kappa * ((Q.one - k * C) * (Q.one - k * C))) ≈ kappa * (xi * xi) := by
        have hxi2 : xi * xi ≈ (x * x) * ((Q.one - k * C) * (Q.one - k * C)) := by
          calc xi * xi ≈ (x * (Q.one - k * C)) * (x * (Q.one - k * C)) := Q.mul_congr hxi_def hxi_def
            _ ≈ x * ((Q.one - k * C) * (x * (Q.one - k * C))) := Q.mul_assoc _ _ _
            _ ≈ x * (((Q.one - k * C) * x) * (Q.one - k * C)) := Q.mul_congr (Q.eqv_refl _) (Q.eqv_symm (Q.mul_assoc _ _ _))
            _ ≈ x * ((x * (Q.one - k * C)) * (Q.one - k * C)) := Q.mul_congr (Q.eqv_refl _) (Q.mul_congr (Q.mul_comm _ _) (Q.eqv_refl _))
            _ ≈ x * (x * ((Q.one - k * C) * (Q.one - k * C))) := Q.mul_congr (Q.eqv_refl _) (Q.mul_assoc _ _ _)
            _ ≈ (x * x) * ((Q.one - k * C) * (Q.one - k * C)) := Q.eqv_symm (Q.mul_assoc _ _ _)
        calc (x * x) * (kappa * ((Q.one - k * C) * (Q.one - k * C)))
            ≈ ((x * x) * kappa) * ((Q.one - k * C) * (Q.one - k * C)) := Q.eqv_symm (Q.mul_assoc _ _ _)
          _ ≈ (kappa * (x * x)) * ((Q.one - k * C) * (Q.one - k * C)) := Q.mul_congr (Q.mul_comm _ _) (Q.eqv_refl _)
          _ ≈ kappa * ((x * x) * ((Q.one - k * C) * (Q.one - k * C))) := Q.mul_assoc _ _ _
          _ ≈ kappa * (xi * xi) := Q.mul_congr (Q.eqv_refl _) (Q.eqv_symm hxi2)
      exact Q.le_trans (Q.le_of_eqv hlhs) (Q.le_trans hmul (Q.le_of_eqv hrhs))
    exact Q.lt_irrefl _ (Q.lt_of_lt_of_le (Q.lt_of_le_of_lt hpair hstrict) hclos_x2)

/-- Double-Contact Transfer (`DC(3/4)`) Linear Combination Lemma:
    If `theta1 >= 0`, `theta2 >= 0`, `G1 >= c`, `G2 >= c`, and `H_avg >= theta1*G1 + theta2*G2 + L_half + e`,
    then `H_avg >= (theta1 + theta2)*c + L_half + e`. -/
theorem dc_transfer_step (theta1 theta2 G1 G2 c L_half e H_avg : Q)
    (ht1 : Q.zero ≤ theta1) (ht2 : Q.zero ≤ theta2)
    (hG1 : c ≤ G1) (hG2 : c ≤ G2)
    (hH : theta1 * G1 + theta2 * G2 + L_half + e ≤ H_avg) :
    (theta1 + theta2) * c + L_half + e ≤ H_avg := by
  have h1 : theta1 * c ≤ theta1 * G1 := Q.mul_le_mul_of_nonneg_left ht1 hG1
  have h2 : theta2 * c ≤ theta2 * G2 := Q.mul_le_mul_of_nonneg_left ht2 hG2
  have hsum : (theta1 + theta2) * c ≤ theta1 * G1 + theta2 * G2 :=
    Q.le_trans (Q.le_of_eqv (Q.add_mul theta1 theta2 c)) (Q.add_le_add h1 h2)
  exact Q.le_trans (Q.add_le_add_right e (Q.add_le_add_right L_half hsum)) hH

-- ============================================================================
-- SECTION 4: EXACT CHEBYSHEV PROFILE EVALUATOR AND GATE / STITCHING CHECKERS
-- ============================================================================

def evalChebInnerAux (m : Q) (t_prev t_curr : Q) (t0_prev t0_curr : Int) (denom : Int) (hden : 0 < denom) :
    List Int → Q
  | [] => Q.zero
  | num :: rest =>
    let coeff : Q := ⟨num, denom, hden⟩
    let term := coeff * (t_curr - Q.ofInt t0_curr)
    let t_next := Q.ofInt 2 * m * t_curr - t_prev
    let t0_next := -t0_prev
    term + evalChebInnerAux m t_curr t_next t0_curr t0_next denom hden rest

def evalChebProfile (m : Q) (nums : List Int) (denom : Int) (hden : 0 < denom) : Q :=
  (Q.one - m * m) * (Q.one + evalChebInnerAux m Q.one m 1 0 denom hden nums)

def maxQ (a b : Q) : Q := if a ≤ b then b else a

def checkProp1Band (p_lo p_hi rho_lo rho_hi phi eta kap_lo kap_hi k_max : Q)
    (nums : List Int) (denom : Int) (hden : 0 < denom) : Bool :=
  let maxPhi := maxQ phi (Q.one - phi)
  let maxKap := maxQ kap_lo kap_hi
  let half : Q := ⟨1, 2, by decide⟩
  decide (Q.zero ≤ p_lo) &&
  decide (p_lo < p_hi) &&
  decide (p_hi < half) &&
  decide (rho_lo ≈ Q.one - Q.ofInt 2 * p_hi) &&
  decide (rho_hi ≈ Q.one - Q.ofInt 2 * p_lo) &&
  -- Exact linear + squared Proposition 1 Gate:
  -- 1 - max(phi, 1-phi)/eta > 0  AND  (eta - max(phi, 1-phi))^2 > k_max^2 * max(kap_lo, kap_hi) * eta
  decide (maxPhi < eta) &&
  decide ((k_max * k_max) * maxKap * eta < (eta - maxPhi) * (eta - maxPhi)) &&
  -- Exact Chebyshev profile normalization: B(0) = 1, B(-1) = 0, B(1) = 0
  decide (evalChebProfile Q.zero nums denom hden ≈ Q.one) &&
  decide (evalChebProfile (Q.ofInt (-1)) nums denom hden ≈ Q.zero) &&
  decide (evalChebProfile Q.one nums denom hden ≈ Q.zero)

def checkTileChain (cur : Q) : List (Q × Q) → Bool
  | [] => decide (Q.one ≤ cur)
  | (lo, hi) :: rest => decide (lo ≤ cur) && decide (lo < hi) && checkTileChain (maxQ cur hi) rest

theorem tile_chain_covers (cur : Q) (tiles : List (Q × Q))
    (hchk : checkTileChain cur tiles = true) :
    ∀ rho : Q, cur ≤ rho → rho ≤ Q.one →
      (∃ t ∈ tiles, t.1 ≤ rho ∧ rho ≤ t.2) ∨ Q.one ≤ cur := by
  induction tiles generalizing cur with
  | nil =>
    intro rho _ _
    right
    simp only [checkTileChain, decide_eq_true_eq] at hchk
    exact hchk
  | cons hd rest ih =>
    rcases hd with ⟨lo, hi⟩
    simp only [checkTileChain, Bool.and_eq_true, decide_eq_true_eq] at hchk
    rcases hchk with ⟨⟨hlo, _⟩, hrest⟩
    intro rho hcur h1
    cases Q.le_total rho hi with
    | inl hle =>
      left
      exact ⟨(lo, hi), List.Mem.head rest, Q.le_trans hlo hcur, hle⟩
    | inr hge =>
      have hmax : maxQ cur hi ≤ rho := by
        unfold maxQ
        split
        · exact hge
        · exact hcur
      cases ih (maxQ cur hi) hrest rho hmax h1 with
      | inl hex =>
        left
        rcases hex with ⟨t, ht, htl, hth⟩
        exact ⟨t, List.Mem.tail _ ht, htl, hth⟩
      | inr hdone =>
        -- maxQ cur hi >= 1; if hi >= 1 then rho <= 1 <= hi so (lo, hi) covers rho!
        unfold maxQ at hdone
        split at hdone
        · left
          exact ⟨(lo, hi), List.Mem.head rest, Q.le_trans hlo hcur, Q.le_trans h1 hdone⟩
        · right; exact hdone


-- ============================================================================
-- SECTION 5: GENERATED EXACT CERTIFICATES (certificates.json SHA-256: 14a67910e162317fe265bfd84183f7ee7b748b4eae2d3960e1774a5cbc6cfcf0)
-- ============================================================================

def certificatesJsonSha256 : String := "14a67910e162317fe265bfd84183f7ee7b748b4eae2d3960e1774a5cbc6cfcf0"

def sHi : Q := Q.mk 119 100 (by decide)

/-- Exact rational upper bound `2 < (119/100)^4` (`200000000 < 200533921`). -/
theorem exact_s_hi_bound : Q.ofInt 2 < Q.pow sHi 4 := by
  decide

def veryLowPoly16 : List Int := [5, 0, 0, 0, 0, 0, 0, 0, (-110 : Int), 0, 0, 512, (-440 : Int), 0, 0, 0, 33]
def veryLowQ4Poly12 : List Int := [5, 20, 50, 100, 175, 280, 420, 600, 715, 660, 330, 132, 33]
def veryLowSplits : List (Int × Int × Int) := [(0, 119, 100)]

/-- Exact algebraic identity: `512 * P_very_low(s) = (s - 1)^4 * q4(s)` for EVERY rational `s : Q`. -/
def mulPoly4By12 (a4 b12 : List Int) (k : Nat) : Int :=
  sumInt 5 (fun i => if i ≤ k then coeffAt a4 i * coeffAt b12 (k - i) else 0)

theorem very_low_factorization_coeffs :
    (List.range 17).all (fun k => decide (coeffAt veryLowPoly16 k = mulPoly4By12 [1, -4, 6, -4, 1] veryLowQ4Poly12 k)) = true := by
  decide

theorem very_low_q4_bernstein_check :
    checkBern12PartitionNonEmpty veryLowQ4Poly12 Q.zero sHi veryLowSplits = true := by
  decide

/-- Universal Very-Low Nonlocal AM-GM Scalar Majorant (`(0, 2/25]`):
    For EVERY rational `s in [0, 119/100]`, the factored degree-12 quotient `q4(s) >= 0`,
    and hence `(s - 1)^4 * q4(s) >= 0`. -/
theorem very_low_amgm_nonneg :
    ∀ s : Q, Q.zero ≤ s → s ≤ sHi → Q.zero ≤ Q.pow (s - Q.one) 4 * evalPoly12 veryLowQ4Poly12 s := by
  intro s hs0 hs1
  exact Q.mul_nonneg (Q.quad_nonneg (s - Q.one))
    (bernstein12_partition_nonneg veryLowQ4Poly12 Q.zero sHi veryLowSplits very_low_q4_bernstein_check s hs0 hs1)

-- Regime 1 LP Band 1: rho in [2/25, 6/25] (D_minus=100000, D_plus=100000)
def r1Row1PolyMinus : List Int := [539, 0, 0, 0, (-12732 : Int), 0, 0, 100000, (-101834 : Int), 0, 0, 0, 14055]
def r1Row1SplitsMinus : List (Int × Int × Int) := [(0, 119, 200), (1904, 2023, 3200), (2023, 2142, 3200), (1071, 1190, 1600), (595, 714, 800), (1428, 1547, 1600), (6188, 6307, 6400), (6307, 6426, 6400), (3213, 3332, 3200), (833, 952, 800)]
def r1Row1PolyPlus : List Int := [539, 0, 0, 0, (-11082 : Int), 0, 0, 100000, (-103474 : Int), 0, 0, 0, 14055]
def r1Row1SplitsPlus : List (Int × Int × Int) := [(0, 119, 200), (238, 357, 400), (1428, 1547, 1600), (3094, 3213, 3200), (6426, 6545, 6400), (6545, 6664, 6400), (833, 952, 800)]

theorem r1_row1_ab_bounds :
    (Q.mk 2811 20000 (by decide) * Q.mk 6 25 (by decide) * Q.mk 6 25 (by decide) ≤ Q.mk 41 5000 (by decide)) ∧
    (Q.mk 41 5000 (by decide) ≤ Q.mk 2811 20000 (by decide) * Q.mk 2 25 (by decide)) := by
  decide

theorem r1_row1_minus_check :
    checkBern12PartitionNonEmpty r1Row1PolyMinus Q.zero sHi r1Row1SplitsMinus = true := by
  decide

theorem r1_row1_plus_check :
    checkBern12PartitionNonEmpty r1Row1PolyPlus Q.zero sHi r1Row1SplitsPlus = true := by
  decide

theorem r1_row1_minus_nonneg :
    ∀ s : Q, Q.zero ≤ s → s ≤ sHi → Q.zero ≤ evalPoly12 r1Row1PolyMinus s :=
  bernstein12_partition_nonneg r1Row1PolyMinus Q.zero sHi r1Row1SplitsMinus r1_row1_minus_check

theorem r1_row1_plus_nonneg :
    ∀ s : Q, Q.zero ≤ s → s ≤ sHi → Q.zero ≤ evalPoly12 r1Row1PolyPlus s :=
  bernstein12_partition_nonneg r1Row1PolyPlus Q.zero sHi r1Row1SplitsPlus r1_row1_plus_check

-- Regime 1 LP Band 2: rho in [6/25, 9/25] (D_minus=100000, D_plus=50000)
def r1Row2PolyMinus : List Int := [748, 0, 0, 0, (-14175 : Int), 0, 0, 100000, (-100010 : Int), 0, 0, 0, 13536]
def r1Row2SplitsMinus : List (Int × Int × Int) := [(0, 119, 200), (952, 1071, 1600), (4284, 4403, 6400), (4403, 4522, 6400), (2261, 2380, 3200), (595, 714, 800), (2856, 2975, 3200), (5950, 6069, 6400), (6069, 6188, 6400), (1547, 1666, 1600), (833, 952, 800)]
def r1Row2PolyPlus : List Int := [374, 0, 0, 0, (-5261 : Int), 0, 0, 50000, (-51769 : Int), 0, 0, 0, 6768]
def r1Row2SplitsPlus : List (Int × Int × Int) := [(0, 119, 200), (238, 357, 400), (714, 833, 800), (13328, 13447, 12800), (13447, 13566, 12800), (6783, 6902, 6400), (3451, 3570, 3200), (1785, 1904, 1600)]

theorem r1_row2_ab_bounds :
    (Q.mk 423 3125 (by decide) * Q.mk 9 25 (by decide) * Q.mk 9 25 (by decide) ≤ Q.mk 441 25000 (by decide)) ∧
    (Q.mk 441 25000 (by decide) ≤ Q.mk 423 3125 (by decide) * Q.mk 6 25 (by decide)) := by
  decide

theorem r1_row2_minus_check :
    checkBern12PartitionNonEmpty r1Row2PolyMinus Q.zero sHi r1Row2SplitsMinus = true := by
  decide

theorem r1_row2_plus_check :
    checkBern12PartitionNonEmpty r1Row2PolyPlus Q.zero sHi r1Row2SplitsPlus = true := by
  decide

theorem r1_row2_minus_nonneg :
    ∀ s : Q, Q.zero ≤ s → s ≤ sHi → Q.zero ≤ evalPoly12 r1Row2PolyMinus s :=
  bernstein12_partition_nonneg r1Row2PolyMinus Q.zero sHi r1Row2SplitsMinus r1_row2_minus_check

theorem r1_row2_plus_nonneg :
    ∀ s : Q, Q.zero ≤ s → s ≤ sHi → Q.zero ≤ evalPoly12 r1Row2PolyPlus s :=
  bernstein12_partition_nonneg r1Row2PolyPlus Q.zero sHi r1Row2SplitsPlus r1_row2_plus_check

-- Regime 1 LP Band 3: rho in [9/25, 43/100] (D_minus=100000, D_plus=100000)
def r1Row3PolyMinus : List Int := [520, 0, 0, 0, (-12378 : Int), 0, 0, 100000, (-103539 : Int), 0, 0, 0, 15580]
def r1Row3SplitsMinus : List (Int × Int × Int) := [(0, 119, 200), (1904, 2023, 3200), (2023, 2142, 3200), (1071, 1190, 1600), (595, 714, 800), (2856, 2975, 3200), (5950, 6069, 6400), (6069, 6188, 6400), (1547, 1666, 1600), (833, 952, 800)]
def r1Row3PolyPlus : List Int := [520, 0, 0, 0, (-4326 : Int), 0, 0, 100000, (-110881 : Int), 0, 0, 0, 15580]
def r1Row3SplitsPlus : List (Int × Int × Int) := [(0, 119, 200), (238, 357, 400), (714, 833, 800), (6664, 6783, 6400), (13566, 13685, 12800), (27370, 27489, 25600), (27489, 27608, 25600), (3451, 3570, 3200), (1785, 1904, 1600)]

theorem r1_row3_ab_bounds :
    (Q.mk 779 5000 (by decide) * Q.mk 43 100 (by decide) * Q.mk 43 100 (by decide) ≤ Q.mk 3671 100000 (by decide)) ∧
    (Q.mk 3671 100000 (by decide) ≤ Q.mk 779 5000 (by decide) * Q.mk 9 25 (by decide)) := by
  decide

theorem r1_row3_minus_check :
    checkBern12PartitionNonEmpty r1Row3PolyMinus Q.zero sHi r1Row3SplitsMinus = true := by
  decide

theorem r1_row3_plus_check :
    checkBern12PartitionNonEmpty r1Row3PolyPlus Q.zero sHi r1Row3SplitsPlus = true := by
  decide

theorem r1_row3_minus_nonneg :
    ∀ s : Q, Q.zero ≤ s → s ≤ sHi → Q.zero ≤ evalPoly12 r1Row3PolyMinus s :=
  bernstein12_partition_nonneg r1Row3PolyMinus Q.zero sHi r1Row3SplitsMinus r1_row3_minus_check

theorem r1_row3_plus_nonneg :
    ∀ s : Q, Q.zero ≤ s → s ≤ sHi → Q.zero ≤ evalPoly12 r1Row3PolyPlus s :=
  bernstein12_partition_nonneg r1Row3PolyPlus Q.zero sHi r1Row3SplitsPlus r1_row3_plus_check

-- Regime 1 LP Band 4: rho in [43/100, 93/200] (D_minus=100000, D_plus=100000)
def r1Row4PolyMinus : List Int := [419, 0, 0, 0, (-11446 : Int), 0, 0, 100000, (-105411 : Int), 0, 0, 0, 16661]
def r1Row4SplitsMinus : List (Int × Int × Int) := [(0, 119, 200), (1904, 2023, 3200), (2023, 2142, 3200), (1071, 1190, 1600), (595, 714, 800), (2856, 2975, 3200), (5950, 6069, 6400), (6069, 6188, 6400), (1547, 1666, 1600), (833, 952, 800)]
def r1Row4PolyPlus : List Int := [419, 0, 0, 0, (-1650 : Int), 0, 0, 100000, (-114271 : Int), 0, 0, 0, 16661]
def r1Row4SplitsPlus : List (Int × Int × Int) := [(0, 119, 200), (238, 357, 400), (714, 833, 800), (6664, 6783, 6400), (6783, 6902, 6400), (3451, 3570, 3200), (1785, 1904, 1600)]

theorem r1_row4_ab_bounds :
    (Q.mk 16661 100000 (by decide) * Q.mk 93 200 (by decide) * Q.mk 93 200 (by decide) ≤ Q.mk 443 10000 (by decide)) ∧
    (Q.mk 443 10000 (by decide) ≤ Q.mk 16661 100000 (by decide) * Q.mk 43 100 (by decide)) := by
  decide

theorem r1_row4_minus_check :
    checkBern12PartitionNonEmpty r1Row4PolyMinus Q.zero sHi r1Row4SplitsMinus = true := by
  decide

theorem r1_row4_plus_check :
    checkBern12PartitionNonEmpty r1Row4PolyPlus Q.zero sHi r1Row4SplitsPlus = true := by
  decide

theorem r1_row4_minus_nonneg :
    ∀ s : Q, Q.zero ≤ s → s ≤ sHi → Q.zero ≤ evalPoly12 r1Row4PolyMinus s :=
  bernstein12_partition_nonneg r1Row4PolyMinus Q.zero sHi r1Row4SplitsMinus r1_row4_minus_check

theorem r1_row4_plus_nonneg :
    ∀ s : Q, Q.zero ≤ s → s ≤ sHi → Q.zero ≤ evalPoly12 r1Row4PolyPlus s :=
  bernstein12_partition_nonneg r1Row4PolyPlus Q.zero sHi r1Row4SplitsPlus r1_row4_plus_check

-- Master exact rational tile list (24 overlapping tiles covering [0, 1])
def masterTiles : List (Q × Q) := [
  (Q.mk 0 1 (by decide), Q.mk 2 25 (by decide)),
  (Q.mk 2 25 (by decide), Q.mk 6 25 (by decide)),
  (Q.mk 6 25 (by decide), Q.mk 9 25 (by decide)),
  (Q.mk 9 25 (by decide), Q.mk 43 100 (by decide)),
  (Q.mk 43 100 (by decide), Q.mk 93 200 (by decide)),
  (Q.mk 58 125 (by decide), Q.mk 59 125 (by decide)),
  (Q.mk 47 100 (by decide), Q.mk 12 25 (by decide)),
  (Q.mk 237 500 (by decide), Q.mk 62 125 (by decide)),
  (Q.mk 247 500 (by decide), Q.mk 131 250 (by decide)),
  (Q.mk 13 25 (by decide), Q.mk 14 25 (by decide)),
  (Q.mk 139 250 (by decide), Q.mk 151 250 (by decide)),
  (Q.mk 3 5 (by decide), Q.mk 82 125 (by decide)),
  (Q.mk 163 250 (by decide), Q.mk 71 100 (by decide)),
  (Q.mk 353 500 (by decide), Q.mk 191 250 (by decide)),
  (Q.mk 19 25 (by decide), Q.mk 102 125 (by decide)),
  (Q.mk 203 250 (by decide), Q.mk 108 125 (by decide)),
  (Q.mk 43 50 (by decide), Q.mk 113 125 (by decide)),
  (Q.mk 9 10 (by decide), Q.mk 117 125 (by decide)),
  (Q.mk 467 500 (by decide), Q.mk 479 500 (by decide)),
  (Q.mk 239 250 (by decide), Q.mk 243 250 (by decide)),
  (Q.mk 97 100 (by decide), Q.mk 491 500 (by decide)),
  (Q.mk 981 1000 (by decide), Q.mk 2469 2500 (by decide)),
  (Q.mk 987 1000 (by decide), Q.mk 2481 2500 (by decide)),
  (Q.mk 124 125 (by decide), Q.mk 1 1 (by decide))
]

theorem master_stitching_check : checkTileChain Q.zero masterTiles = true := by
  decide

/-- Master Exact Rational Stitching Cover of `[0, 1]`:
    Every rational `rho in [0, 1]` lies in at least one certified tile of `masterTiles`. -/
theorem master_stitching_cover :
    ∀ rho : Q, Q.zero ≤ rho → rho ≤ Q.one → ∃ t ∈ masterTiles, t.1 ≤ rho ∧ rho ≤ t.2 := by
  intro rho h0 h1
  cases tile_chain_covers Q.zero masterTiles master_stitching_check rho h0 h1 with
  | inl hex => exact hex
  | inr hcontra =>
    have : ¬ (Q.one ≤ Q.zero) := by decide
    exact (this hcontra).elim

theorem band_R2a_0_gate_and_norm :
    checkProp1Band
      (Q.mk 33 125 (by decide)) (Q.mk 67 250 (by decide)) (Q.mk 58 125 (by decide)) (Q.mk 59 125 (by decide))
      (Q.mk 1 2 (by decide)) (Q.mk 32 25 (by decide)) (Q.mk 1489 1250 (by decide)) (Q.mk 1491 1250 (by decide)) (Q.mk 2851 5000 (by decide))
      [178399, 114627, 73750, 51116, 34324, 23945, 15919, 10830, 6886, 4435, 2586, 1516, 750, 373, 125, 46] 100000 (by decide) = true := by
  decide

theorem band_R2a_1_gate_and_norm :
    checkProp1Band
      (Q.mk 13 50 (by decide)) (Q.mk 53 200 (by decide)) (Q.mk 47 100 (by decide)) (Q.mk 12 25 (by decide))
      (Q.mk 1 2 (by decide)) (Q.mk 32 25 (by decide)) (Q.mk 1487 1250 (by decide)) (Q.mk 2979 2500 (by decide)) (Q.mk 1421 2500 (by decide))
      [177650, 114094, 73378, 50889, 34171, 23877, 15872, 10833, 6884, 4461, 2596, 1541, 757, 386, 127, 49] 100000 (by decide) = true := by
  decide

theorem band_R2a_2_gate_and_norm :
    checkProp1Band
      (Q.mk 63 250 (by decide)) (Q.mk 263 1000 (by decide)) (Q.mk 237 500 (by decide)) (Q.mk 62 125 (by decide))
      (Q.mk 1 2 (by decide)) (Q.mk 32 25 (by decide)) (Q.mk 5931 5000 (by decide)) (Q.mk 2977 2500 (by decide)) (Q.mk 709 1250 (by decide))
      [175699, 112596, 72271, 50102, 33630, 23494, 15626, 10658, 6786, 4388, 2563, 1512, 749, 375, 126, 46] 100000 (by decide) = true := by
  decide

theorem band_R2a_3_gate_and_norm :
    checkProp1Band
      (Q.mk 119 500 (by decide)) (Q.mk 253 1000 (by decide)) (Q.mk 247 500 (by decide)) (Q.mk 131 250 (by decide))
      (Q.mk 13 25 (by decide)) (Q.mk 32 25 (by decide)) (Q.mk 5901 5000 (by decide)) (Q.mk 2967 2500 (by decide)) (Q.mk 561 1000 (by decide))
      [174623, 112284, 72213, 50417, 33948, 23951, 15999, 11098, 7126, 4765, 2818, 1757, 884, 484, 167, 74] 100000 (by decide) = true := by
  decide

theorem band_R2a_4_gate_and_norm :
    checkProp1Band
      (Q.mk 11 50 (by decide)) (Q.mk 6 25 (by decide)) (Q.mk 13 25 (by decide)) (Q.mk 14 25 (by decide))
      (Q.mk 13 25 (by decide)) (Q.mk 32 25 (by decide)) (Q.mk 2929 2500 (by decide)) (Q.mk 2953 2500 (by decide)) (Q.mk 1381 2500 (by decide))
      [169716, 108657, 69602, 48625, 32729, 23150, 15489, 10791, 6953, 4678, 2782, 1747, 886, 489, 171, 75] 100000 (by decide) = true := by
  decide

theorem band_R2b_1_gate_and_norm :
    checkProp1Band
      (Q.mk 99 500 (by decide)) (Q.mk 111 500 (by decide)) (Q.mk 139 250 (by decide)) (Q.mk 151 250 (by decide))
      (Q.mk 1 2 (by decide)) (Q.mk 31 25 (by decide)) (Q.mk 717 625 (by decide)) (Q.mk 2899 2500 (by decide)) (Q.mk 2729 5000 (by decide))
      [160543, 101732, 64328, 44782, 29889, 21107, 14016, 9760, 6240, 4193, 2464, 1540, 763, 413, 136, 56] 100000 (by decide) = true := by
  decide

theorem band_R2b_2_gate_and_norm :
    checkProp1Band
      (Q.mk 43 250 (by decide)) (Q.mk 1 5 (by decide)) (Q.mk 3 5 (by decide)) (Q.mk 82 125 (by decide))
      (Q.mk 53 100 (by decide)) (Q.mk 6 5 (by decide)) (Q.mk 5649 5000 (by decide)) (Q.mk 1433 1250 (by decide)) (Q.mk 2639 5000 (by decide))
      [149259, 92706, 57364, 39411, 25937, 18119, 11916, 8200, 5200, 3379, 1985, 1141, 594, 261, 112, 22] 100000 (by decide) = true := by
  decide

theorem band_R2b_3_gate_and_norm :
    checkProp1Band
      (Q.mk 29 200 (by decide)) (Q.mk 87 500 (by decide)) (Q.mk 163 250 (by decide)) (Q.mk 71 100 (by decide))
      (Q.mk 53 100 (by decide)) (Q.mk 31 25 (by decide)) (Q.mk 5559 5000 (by decide)) (Q.mk 2829 2500 (by decide)) (Q.mk 2519 5000 (by decide))
      [136463, 83474, 50702, 34729, 22720, 15909, 10522, 7303, 4720, 3095, 1881, 1082, 596, 251, 118, 14] 100000 (by decide) = true := by
  decide

theorem band_R2b_4_gate_and_norm :
    checkProp1Band
      (Q.mk 59 500 (by decide)) (Q.mk 147 1000 (by decide)) (Q.mk 353 500 (by decide)) (Q.mk 191 250 (by decide))
      (Q.mk 53 100 (by decide)) (Q.mk 31 25 (by decide)) (Q.mk 5437 5000 (by decide)) (Q.mk 11107 10000 (by decide)) (Q.mk 593 1250 (by decide))
      [123583, 74823, 44500, 30708, 19917, 14151, 9369, 6656, 4328, 2930, 1791, 1073, 604, 270, 113, 31] 100000 (by decide) = true := by
  decide

theorem band_R2b_5_gate_and_norm :
    checkProp1Band
      (Q.mk 23 250 (by decide)) (Q.mk 3 25 (by decide)) (Q.mk 19 25 (by decide)) (Q.mk 102 125 (by decide))
      (Q.mk 57 100 (by decide)) (Q.mk 31 25 (by decide)) (Q.mk 5291 5000 (by decide)) (Q.mk 678 625 (by decide)) (Q.mk 1099 2500 (by decide))
      [112350, 67513, 38932, 26754, 16897, 11925, 7670, 5410, 3421, 2268, 1368, 799, 458, 185, 101, 26] 100000 (by decide) = true := by
  decide

theorem band_R2b_6_gate_and_norm :
    checkProp1Band
      (Q.mk 17 250 (by decide)) (Q.mk 47 500 (by decide)) (Q.mk 203 250 (by decide)) (Q.mk 108 125 (by decide))
      (Q.mk 57 100 (by decide)) (Q.mk 31 25 (by decide)) (Q.mk 5153 5000 (by decide)) (Q.mk 663 625 (by decide)) (Q.mk 1997 5000 (by decide))
      [96834, 57956, 31443, 22455, 13298, 9927, 6003, 4658, 2617, 2156, 990, 865, 342, 236, 68, 40] 100000 (by decide) = true := by
  decide

theorem band_R2b_7_gate_and_norm :
    checkProp1Band
      (Q.mk 6 125 (by decide)) (Q.mk 7 100 (by decide)) (Q.mk 43 50 (by decide)) (Q.mk 113 125 (by decide))
      (Q.mk 61 100 (by decide)) (Q.mk 31 25 (by decide)) (Q.mk 4963 5000 (by decide)) (Q.mk 5119 5000 (by decide)) (Q.mk 1769 5000 (by decide))
      [86444, 49917, 27992, 18084, 12071, 7351, 5657, 3041, 2650, 1147, 1140, 359, 451, 84, 98, 35] 100000 (by decide) = true := by
  decide

theorem band_R2b_8_gate_and_norm :
    checkProp1Band
      (Q.mk 4 125 (by decide)) (Q.mk 1 20 (by decide)) (Q.mk 9 10 (by decide)) (Q.mk 117 125 (by decide))
      (Q.mk 61 100 (by decide)) (Q.mk 31 25 (by decide)) (Q.mk 4823 5000 (by decide)) (Q.mk 4983 5000 (by decide)) (Q.mk 1533 5000 (by decide))
      [75031, 39393, 24185, 12731, 10652, 4517, 5196, 1545, 2589, 368, 1223, 1, 513, (-27 : Int), 107, 24] 100000 (by decide) = true := by
  decide

theorem band_R2b_9_gate_and_norm :
    checkProp1Band
      (Q.mk 21 1000 (by decide)) (Q.mk 33 1000 (by decide)) (Q.mk 467 500 (by decide)) (Q.mk 479 500 (by decide))
      (Q.mk 13 20 (by decide)) (Q.mk 31 25 (by decide)) (Q.mk 4639 5000 (by decide)) (Q.mk 4773 5000 (by decide)) (Q.mk 319 1250 (by decide))
      [64563, 34658, 20880, 10701, 9423, 3553, 4670, 978, 2357, 65, 1165, (-165 : Int), 511, (-103 : Int), 117, 10] 100000 (by decide) = true := by
  decide

theorem band_R3a_0_gate_and_norm :
    checkProp1Band
      (Q.mk 7 500 (by decide)) (Q.mk 11 500 (by decide)) (Q.mk 239 250 (by decide)) (Q.mk 243 250 (by decide))
      (Q.mk 4 5 (by decide)) (Q.mk 28 25 (by decide)) (Q.mk 2467 2500 (by decide)) (Q.mk 201 200 (by decide)) (Q.mk 37 200 (by decide))
      [54263, 32717, 13153, 12511, 4204, 5740, 1049, 2975, (-45 : Int), 1451, (-59 : Int), 366, 171, (-11 : Int), 65, 10] 100000 (by decide) = true := by
  decide

theorem band_R3a_1_gate_and_norm :
    checkProp1Band
      (Q.mk 9 1000 (by decide)) (Q.mk 3 200 (by decide)) (Q.mk 97 100 (by decide)) (Q.mk 491 500 (by decide))
      (Q.mk 4 5 (by decide)) (Q.mk 28 25 (by decide)) (Q.mk 4853 5000 (by decide)) (Q.mk 989 1000 (by decide)) (Q.mk 773 5000 (by decide))
      [45152, 31611, 9898, 11766, 3496, 4737, 1208, 2354, (-15 : Int), 1350, (-210 : Int), 439, 74, 16, 50, 8] 100000 (by decide) = true := by
  decide

theorem band_R3a_2a_gate_and_norm :
    checkProp1Band
      (Q.mk 31 5000 (by decide)) (Q.mk 19 2000 (by decide)) (Q.mk 981 1000 (by decide)) (Q.mk 2469 2500 (by decide))
      (Q.mk 4 5 (by decide)) (Q.mk 28 25 (by decide)) (Q.mk 4741 5000 (by decide)) (Q.mk 2403 2500 (by decide)) (Q.mk 311 2500 (by decide))
      [38839, 30438, 7901, 11314, 2734, 4404, 1020, 2107, (-72 : Int), 1291, (-309 : Int), 481, 6, 32, 41, 4] 100000 (by decide) = true := by
  decide

theorem band_R3a_2b_gate_and_norm :
    checkProp1Band
      (Q.mk 19 5000 (by decide)) (Q.mk 13 2000 (by decide)) (Q.mk 987 1000 (by decide)) (Q.mk 2481 2500 (by decide))
      (Q.mk 21 25 (by decide)) (Q.mk 28 25 (by decide)) (Q.mk 586 625 (by decide)) (Q.mk 4757 5000 (by decide)) (Q.mk 519 5000 (by decide))
      [34044, 28695, 6663, 10431, 2363, 3932, 910, 1821, (-15 : Int), 1048, (-176 : Int), 297, 111, (-57 : Int), 74, (-12 : Int)] 100000 (by decide) = true := by
  decide

theorem band_R3b_1_gate_and_norm :
    checkProp1Band
      (Q.mk 0 1 (by decide)) (Q.mk 1 250 (by decide)) (Q.mk 124 125 (by decide)) (Q.mk 1 1 (by decide))
      (Q.mk 13 20 (by decide)) (Q.mk 21 20 (by decide)) (Q.mk 1891 2000 (by decide)) (Q.mk 1891 2000 (by decide)) (Q.mk 21 400 (by decide))
      [12663, 21292, 904, 6787, (-742 : Int), 2474, (-597 : Int), 775, (-155 : Int), 105] 100000 (by decide) = true := by
  decide

/-- Master Certification Bundle:
    Combines exact rational stitching of `[0, 1]`, `2 < (119/100)^4`, universal degree-12
    Bernstein positivity of the very-low AM-GM majorant and all 8 Regime-1 LP majorants,
    and exact rational Proposition 1 gate + Chebyshev profile normalization for all 19 bands. -/
theorem alpha_3_4_master_certificates :
    (Q.ofInt 2 < Q.pow sHi 4) ∧
    (∀ rho : Q, Q.zero ≤ rho → rho ≤ Q.one → ∃ t ∈ masterTiles, t.1 ≤ rho ∧ rho ≤ t.2) ∧
    (∀ s : Q, Q.zero ≤ s → s ≤ sHi → Q.zero ≤ Q.pow (s - Q.one) 4 * evalPoly12 veryLowQ4Poly12 s) ∧
    (∀ s : Q, Q.zero ≤ s → s ≤ sHi → Q.zero ≤ evalPoly12 r1Row1PolyMinus s) ∧
    (∀ s : Q, Q.zero ≤ s → s ≤ sHi → Q.zero ≤ evalPoly12 r1Row1PolyPlus s) ∧
    (∀ s : Q, Q.zero ≤ s → s ≤ sHi → Q.zero ≤ evalPoly12 r1Row2PolyMinus s) ∧
    (∀ s : Q, Q.zero ≤ s → s ≤ sHi → Q.zero ≤ evalPoly12 r1Row2PolyPlus s) ∧
    (∀ s : Q, Q.zero ≤ s → s ≤ sHi → Q.zero ≤ evalPoly12 r1Row3PolyMinus s) ∧
    (∀ s : Q, Q.zero ≤ s → s ≤ sHi → Q.zero ≤ evalPoly12 r1Row3PolyPlus s) ∧
    (∀ s : Q, Q.zero ≤ s → s ≤ sHi → Q.zero ≤ evalPoly12 r1Row4PolyMinus s) ∧
    (∀ s : Q, Q.zero ≤ s → s ≤ sHi → Q.zero ≤ evalPoly12 r1Row4PolyPlus s) ∧
    (checkProp1Band (Q.mk 33 125 (by decide)) (Q.mk 67 250 (by decide)) (Q.mk 58 125 (by decide)) (Q.mk 59 125 (by decide)) (Q.mk 1 2 (by decide)) (Q.mk 32 25 (by decide)) (Q.mk 1489 1250 (by decide)) (Q.mk 1491 1250 (by decide)) (Q.mk 2851 5000 (by decide)) [178399, 114627, 73750, 51116, 34324, 23945, 15919, 10830, 6886, 4435, 2586, 1516, 750, 373, 125, 46] 100000 (by decide) = true) ∧
    (checkProp1Band (Q.mk 13 50 (by decide)) (Q.mk 53 200 (by decide)) (Q.mk 47 100 (by decide)) (Q.mk 12 25 (by decide)) (Q.mk 1 2 (by decide)) (Q.mk 32 25 (by decide)) (Q.mk 1487 1250 (by decide)) (Q.mk 2979 2500 (by decide)) (Q.mk 1421 2500 (by decide)) [177650, 114094, 73378, 50889, 34171, 23877, 15872, 10833, 6884, 4461, 2596, 1541, 757, 386, 127, 49] 100000 (by decide) = true) ∧
    (checkProp1Band (Q.mk 63 250 (by decide)) (Q.mk 263 1000 (by decide)) (Q.mk 237 500 (by decide)) (Q.mk 62 125 (by decide)) (Q.mk 1 2 (by decide)) (Q.mk 32 25 (by decide)) (Q.mk 5931 5000 (by decide)) (Q.mk 2977 2500 (by decide)) (Q.mk 709 1250 (by decide)) [175699, 112596, 72271, 50102, 33630, 23494, 15626, 10658, 6786, 4388, 2563, 1512, 749, 375, 126, 46] 100000 (by decide) = true) ∧
    (checkProp1Band (Q.mk 119 500 (by decide)) (Q.mk 253 1000 (by decide)) (Q.mk 247 500 (by decide)) (Q.mk 131 250 (by decide)) (Q.mk 13 25 (by decide)) (Q.mk 32 25 (by decide)) (Q.mk 5901 5000 (by decide)) (Q.mk 2967 2500 (by decide)) (Q.mk 561 1000 (by decide)) [174623, 112284, 72213, 50417, 33948, 23951, 15999, 11098, 7126, 4765, 2818, 1757, 884, 484, 167, 74] 100000 (by decide) = true) ∧
    (checkProp1Band (Q.mk 11 50 (by decide)) (Q.mk 6 25 (by decide)) (Q.mk 13 25 (by decide)) (Q.mk 14 25 (by decide)) (Q.mk 13 25 (by decide)) (Q.mk 32 25 (by decide)) (Q.mk 2929 2500 (by decide)) (Q.mk 2953 2500 (by decide)) (Q.mk 1381 2500 (by decide)) [169716, 108657, 69602, 48625, 32729, 23150, 15489, 10791, 6953, 4678, 2782, 1747, 886, 489, 171, 75] 100000 (by decide) = true) ∧
    (checkProp1Band (Q.mk 99 500 (by decide)) (Q.mk 111 500 (by decide)) (Q.mk 139 250 (by decide)) (Q.mk 151 250 (by decide)) (Q.mk 1 2 (by decide)) (Q.mk 31 25 (by decide)) (Q.mk 717 625 (by decide)) (Q.mk 2899 2500 (by decide)) (Q.mk 2729 5000 (by decide)) [160543, 101732, 64328, 44782, 29889, 21107, 14016, 9760, 6240, 4193, 2464, 1540, 763, 413, 136, 56] 100000 (by decide) = true) ∧
    (checkProp1Band (Q.mk 43 250 (by decide)) (Q.mk 1 5 (by decide)) (Q.mk 3 5 (by decide)) (Q.mk 82 125 (by decide)) (Q.mk 53 100 (by decide)) (Q.mk 6 5 (by decide)) (Q.mk 5649 5000 (by decide)) (Q.mk 1433 1250 (by decide)) (Q.mk 2639 5000 (by decide)) [149259, 92706, 57364, 39411, 25937, 18119, 11916, 8200, 5200, 3379, 1985, 1141, 594, 261, 112, 22] 100000 (by decide) = true) ∧
    (checkProp1Band (Q.mk 29 200 (by decide)) (Q.mk 87 500 (by decide)) (Q.mk 163 250 (by decide)) (Q.mk 71 100 (by decide)) (Q.mk 53 100 (by decide)) (Q.mk 31 25 (by decide)) (Q.mk 5559 5000 (by decide)) (Q.mk 2829 2500 (by decide)) (Q.mk 2519 5000 (by decide)) [136463, 83474, 50702, 34729, 22720, 15909, 10522, 7303, 4720, 3095, 1881, 1082, 596, 251, 118, 14] 100000 (by decide) = true) ∧
    (checkProp1Band (Q.mk 59 500 (by decide)) (Q.mk 147 1000 (by decide)) (Q.mk 353 500 (by decide)) (Q.mk 191 250 (by decide)) (Q.mk 53 100 (by decide)) (Q.mk 31 25 (by decide)) (Q.mk 5437 5000 (by decide)) (Q.mk 11107 10000 (by decide)) (Q.mk 593 1250 (by decide)) [123583, 74823, 44500, 30708, 19917, 14151, 9369, 6656, 4328, 2930, 1791, 1073, 604, 270, 113, 31] 100000 (by decide) = true) ∧
    (checkProp1Band (Q.mk 23 250 (by decide)) (Q.mk 3 25 (by decide)) (Q.mk 19 25 (by decide)) (Q.mk 102 125 (by decide)) (Q.mk 57 100 (by decide)) (Q.mk 31 25 (by decide)) (Q.mk 5291 5000 (by decide)) (Q.mk 678 625 (by decide)) (Q.mk 1099 2500 (by decide)) [112350, 67513, 38932, 26754, 16897, 11925, 7670, 5410, 3421, 2268, 1368, 799, 458, 185, 101, 26] 100000 (by decide) = true) ∧
    (checkProp1Band (Q.mk 17 250 (by decide)) (Q.mk 47 500 (by decide)) (Q.mk 203 250 (by decide)) (Q.mk 108 125 (by decide)) (Q.mk 57 100 (by decide)) (Q.mk 31 25 (by decide)) (Q.mk 5153 5000 (by decide)) (Q.mk 663 625 (by decide)) (Q.mk 1997 5000 (by decide)) [96834, 57956, 31443, 22455, 13298, 9927, 6003, 4658, 2617, 2156, 990, 865, 342, 236, 68, 40] 100000 (by decide) = true) ∧
    (checkProp1Band (Q.mk 6 125 (by decide)) (Q.mk 7 100 (by decide)) (Q.mk 43 50 (by decide)) (Q.mk 113 125 (by decide)) (Q.mk 61 100 (by decide)) (Q.mk 31 25 (by decide)) (Q.mk 4963 5000 (by decide)) (Q.mk 5119 5000 (by decide)) (Q.mk 1769 5000 (by decide)) [86444, 49917, 27992, 18084, 12071, 7351, 5657, 3041, 2650, 1147, 1140, 359, 451, 84, 98, 35] 100000 (by decide) = true) ∧
    (checkProp1Band (Q.mk 4 125 (by decide)) (Q.mk 1 20 (by decide)) (Q.mk 9 10 (by decide)) (Q.mk 117 125 (by decide)) (Q.mk 61 100 (by decide)) (Q.mk 31 25 (by decide)) (Q.mk 4823 5000 (by decide)) (Q.mk 4983 5000 (by decide)) (Q.mk 1533 5000 (by decide)) [75031, 39393, 24185, 12731, 10652, 4517, 5196, 1545, 2589, 368, 1223, 1, 513, (-27 : Int), 107, 24] 100000 (by decide) = true) ∧
    (checkProp1Band (Q.mk 21 1000 (by decide)) (Q.mk 33 1000 (by decide)) (Q.mk 467 500 (by decide)) (Q.mk 479 500 (by decide)) (Q.mk 13 20 (by decide)) (Q.mk 31 25 (by decide)) (Q.mk 4639 5000 (by decide)) (Q.mk 4773 5000 (by decide)) (Q.mk 319 1250 (by decide)) [64563, 34658, 20880, 10701, 9423, 3553, 4670, 978, 2357, 65, 1165, (-165 : Int), 511, (-103 : Int), 117, 10] 100000 (by decide) = true) ∧
    (checkProp1Band (Q.mk 7 500 (by decide)) (Q.mk 11 500 (by decide)) (Q.mk 239 250 (by decide)) (Q.mk 243 250 (by decide)) (Q.mk 4 5 (by decide)) (Q.mk 28 25 (by decide)) (Q.mk 2467 2500 (by decide)) (Q.mk 201 200 (by decide)) (Q.mk 37 200 (by decide)) [54263, 32717, 13153, 12511, 4204, 5740, 1049, 2975, (-45 : Int), 1451, (-59 : Int), 366, 171, (-11 : Int), 65, 10] 100000 (by decide) = true) ∧
    (checkProp1Band (Q.mk 9 1000 (by decide)) (Q.mk 3 200 (by decide)) (Q.mk 97 100 (by decide)) (Q.mk 491 500 (by decide)) (Q.mk 4 5 (by decide)) (Q.mk 28 25 (by decide)) (Q.mk 4853 5000 (by decide)) (Q.mk 989 1000 (by decide)) (Q.mk 773 5000 (by decide)) [45152, 31611, 9898, 11766, 3496, 4737, 1208, 2354, (-15 : Int), 1350, (-210 : Int), 439, 74, 16, 50, 8] 100000 (by decide) = true) ∧
    (checkProp1Band (Q.mk 31 5000 (by decide)) (Q.mk 19 2000 (by decide)) (Q.mk 981 1000 (by decide)) (Q.mk 2469 2500 (by decide)) (Q.mk 4 5 (by decide)) (Q.mk 28 25 (by decide)) (Q.mk 4741 5000 (by decide)) (Q.mk 2403 2500 (by decide)) (Q.mk 311 2500 (by decide)) [38839, 30438, 7901, 11314, 2734, 4404, 1020, 2107, (-72 : Int), 1291, (-309 : Int), 481, 6, 32, 41, 4] 100000 (by decide) = true) ∧
    (checkProp1Band (Q.mk 19 5000 (by decide)) (Q.mk 13 2000 (by decide)) (Q.mk 987 1000 (by decide)) (Q.mk 2481 2500 (by decide)) (Q.mk 21 25 (by decide)) (Q.mk 28 25 (by decide)) (Q.mk 586 625 (by decide)) (Q.mk 4757 5000 (by decide)) (Q.mk 519 5000 (by decide)) [34044, 28695, 6663, 10431, 2363, 3932, 910, 1821, (-15 : Int), 1048, (-176 : Int), 297, 111, (-57 : Int), 74, (-12 : Int)] 100000 (by decide) = true) ∧
    (checkProp1Band (Q.mk 0 1 (by decide)) (Q.mk 1 250 (by decide)) (Q.mk 124 125 (by decide)) (Q.mk 1 1 (by decide)) (Q.mk 13 20 (by decide)) (Q.mk 21 20 (by decide)) (Q.mk 1891 2000 (by decide)) (Q.mk 1891 2000 (by decide)) (Q.mk 21 400 (by decide)) [12663, 21292, 904, 6787, (-742 : Int), 2474, (-597 : Int), 775, (-155 : Int), 105] 100000 (by decide) = true) := by
  exact ⟨exact_s_hi_bound, master_stitching_cover, very_low_amgm_nonneg,
         r1_row1_minus_nonneg, r1_row1_plus_nonneg,
         r1_row2_minus_nonneg, r1_row2_plus_nonneg,
         r1_row3_minus_nonneg, r1_row3_plus_nonneg,
         r1_row4_minus_nonneg, r1_row4_plus_nonneg,
         band_R2a_0_gate_and_norm, band_R2a_1_gate_and_norm, band_R2a_2_gate_and_norm, band_R2a_3_gate_and_norm, band_R2a_4_gate_and_norm, band_R2b_1_gate_and_norm, band_R2b_2_gate_and_norm, band_R2b_3_gate_and_norm, band_R2b_4_gate_and_norm, band_R2b_5_gate_and_norm, band_R2b_6_gate_and_norm, band_R2b_7_gate_and_norm, band_R2b_8_gate_and_norm, band_R2b_9_gate_and_norm, band_R3a_0_gate_and_norm, band_R3a_1_gate_and_norm, band_R3a_2a_gate_and_norm, band_R3a_2b_gate_and_norm, band_R3b_1_gate_and_norm⟩

end AlphaStability34

#print axioms AlphaStability34.alpha_3_4_master_certificates
#print axioms AlphaStability34.coupled_endpoint_concavity
#print axioms AlphaStability34.prop1_quadratic_closure_step
#print axioms AlphaStability34.dc_transfer_step
#print axioms AlphaStability34.bernstein12_partition_nonneg
