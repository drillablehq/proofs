/-
  PrimorialBarelyLonely.lean
  Self-contained `Init`-only Lean 4.34.0 kernel formalization for Barely Lonely Runners:
    - Exact rational distance predicates & Pigeonhole Dirichlet Approximation Theorem
    - Theorem 1: Primorial Spectral-Gap Theorem (universal upper & lower bounds, odd-n vacuity, coprimality)
    - Theorem 2: Master (k, d, a) Primorial Dual-Modification Theorem (universal upper & lower bounds,
                 Universal Even-n corollary, exact identification of E_8 #1 and E_8 #2)
    - Theorem 3: Unconditional Resolution of Zhang Open Question 5.1 (upper half r | w,
                 r = 1, and ALL n >= 14, ALL 2 <= r <= n/2, ALL w > n via closed-interval exclusion)
    - Theorem 4: Multi-Runner Necessity Toward Zhang Open Question 5.2 (universal open-interval J exclusion)
    - Theorem 5: Core Diophantine Cancellation, Smoothness Obstruction, and Case I Margins
    - Theorem 6: Primorial Tight Family, Rosser-Schoenfeld Explicit Algebraic Margins, and n = 6 Emptiness

  Zero Mathlib, zero `sorry`, zero `admit`, zero `native_decide`, zero `ofReduceBool`,
  zero custom axioms, zero warnings. Standard axioms only: `{propext, Classical.choice, Quot.sound}`.

  Section Map:
    Section 1: Exact Rational Distance Predicates & Integer Remainder Lemmas
    Section 2: Extended Euclidean Algorithm (Bezout) & Modular Inverses
    Section 3: Finite Pigeonhole Principle & Dirichlet's Approximation Theorem (Rational Time)
    Section 4: Theorem 1 (Primorial Spectral-Gap Theorem)
    Section 5: Theorem 2 (Master (k, d, a) Primorial Dual-Modification Theorem)
    Section 6: Theorem 3 (Unconditional Resolution of Zhang Open Question 5.1, all n >= 14)
    Section 7: Theorem 4 (Multi-Runner Necessity Toward Zhang Open Question 5.2)
    Section 8: Theorem 5 & Theorem 6 Algebraic Cores and Concrete Kernel Verifications
-/

namespace PrimorialBarelyLonely

/-! ### Section 1: Exact Rational Distance Predicates & Integer Remainder Lemmas -/

/-- Exact integer absolute value as `Int`. -/
def iabs (x : Int) : Int := if 0 ≤ x then x else -x

theorem iabs_nonneg (x : Int) : 0 ≤ iabs x := by
  unfold iabs; split <;> omega

theorem iabs_neg (x : Int) : iabs (-x) = iabs x := by
  unfold iabs; split <;> split <;> omega

theorem iabs_of_nonneg {x : Int} (h : 0 ≤ x) : iabs x = x := by
  unfold iabs; simp [h]

theorem iabs_of_neg {x : Int} (h : x < 0) : iabs x = -x := by
  unfold iabs
  have : ¬ (0 ≤ x) := by omega
  simp [this]

theorem iabs_mul (x y : Int) : iabs (x * y) = iabs x * iabs y := by
  unfold iabs
  by_cases hx : 0 ≤ x <;> by_cases hy : 0 ≤ y
  · have hxy : 0 ≤ x * y := Int.mul_nonneg hx hy
    simp [hx, hy, hxy]
  · have hy' : y < 0 := by omega
    by_cases hx0 : x = 0
    · subst hx0; simp
    · have hxy : x * y < 0 := Int.mul_neg_of_pos_of_neg (by omega) hy'
      have hxy' : ¬ (0 ≤ x * y) := by omega
      simp [hx, hy, hxy', Int.mul_neg]
  · have hx' : x < 0 := by omega
    by_cases hy0 : y = 0
    · subst hy0; simp
    · have hxy : x * y < 0 := Int.mul_neg_of_neg_of_pos hx' (by omega)
      have hxy' : ¬ (0 ≤ x * y) := by omega
      simp [hx, hy, hxy', Int.neg_mul]
  · have hx' : x < 0 := by omega
    have hy' : y < 0 := by omega
    have hxy : 0 ≤ x * y := by
      have := Int.mul_nonneg (show 0 ≤ -x by omega) (show 0 ≤ -y by omega)
      rw [Int.neg_mul_neg] at this
      exact this
    simp [hx, hy, hxy, Int.neg_mul_neg]

theorem iabs_eq_natAbs (x : Int) : iabs x = (x.natAbs : Int) := by
  unfold iabs; split <;> omega

/-- Exact rational upper bound: `||v * (tNum / tDen)|| <= tauNum / tauDen` (for `tDen, tauDen > 0`). -/
def distLe (v : Nat) (tNum : Int) (tDen : Nat) (tauNum tauDen : Nat) : Prop :=
  ∃ k : Int, iabs ((v : Int) * tNum - k * (tDen : Int)) * (tauDen : Int) ≤ (tauNum : Int) * (tDen : Int)

/-- Exact rational strict upper bound: `||v * (tNum / tDen)|| < tauNum / tauDen`. -/
def distLt (v : Nat) (tNum : Int) (tDen : Nat) (tauNum tauDen : Nat) : Prop :=
  ∃ k : Int, iabs ((v : Int) * tNum - k * (tDen : Int)) * (tauDen : Int) < (tauNum : Int) * (tDen : Int)

/-- Exact rational lower bound: `||v * (tNum / tDen)|| >= tauNum / tauDen`. -/
def distGe (v : Nat) (tNum : Int) (tDen : Nat) (tauNum tauDen : Nat) : Prop :=
  ∀ k : Int, (tauNum : Int) * (tDen : Int) ≤ iabs ((v : Int) * tNum - k * (tDen : Int)) * (tauDen : Int)

/-- Exact rational strict lower bound: `||v * (tNum / tDen)|| > tauNum / tauDen`. -/
def distGt (v : Nat) (tNum : Int) (tDen : Nat) (tauNum tauDen : Nat) : Prop :=
  ∀ k : Int, (tauNum : Int) * (tDen : Int) < iabs ((v : Int) * tNum - k * (tDen : Int)) * (tauDen : Int)

theorem distLe_of_not_distGt {v : Nat} {tNum : Int} {tDen tauNum tauDen : Nat}
    (h : ¬ distGt v tNum tDen tauNum tauDen) : distLe v tNum tDen tauNum tauDen := by
  apply Classical.byContradiction
  intro hne
  apply h
  intro k
  apply Classical.byContradiction
  intro hle
  exact hne ⟨k, by omega⟩

theorem distLt_of_not_distGe {v : Nat} {tNum : Int} {tDen tauNum tauDen : Nat}
    (h : ¬ distGe v tNum tDen tauNum tauDen) : distLt v tNum tDen tauNum tauDen := by
  apply Classical.byContradiction
  intro hne
  apply h
  intro k
  apply Classical.byContradiction
  intro hlt
  exact hne ⟨k, by omega⟩

theorem not_distGt_of_distLe {v : Nat} {tNum : Int} {tDen tauNum tauDen : Nat}
    (h : distLe v tNum tDen tauNum tauDen) : ¬ distGt v tNum tDen tauNum tauDen := by
  rcases h with ⟨k, hk⟩
  intro hgt
  have := hgt k
  omega

theorem not_distGe_of_distLt {v : Nat} {tNum : Int} {tDen tauNum tauDen : Nat}
    (h : distLt v tNum tDen tauNum tauDen) : ¬ distGe v tNum tDen tauNum tauDen := by
  rcases h with ⟨k, hk⟩
  intro hge
  have := hge k
  omega

/-- If `x = q * d + r` with `0 ≤ r < d`, then `min(r, d - r) ≤ iabs (x - k * d)` for all `k`. -/
theorem iabs_sub_mul_ge_of_rem {x d r : Int} (hd : 0 < d) (hr0 : 0 ≤ r) (hrd : r < d)
    (hmod : ∃ q : Int, x = q * d + r) (k : Int) :
    min r (d - r) ≤ iabs (x - k * d) := by
  rcases hmod with ⟨q, rfl⟩
  have hrew : q * d + r - k * d = (q - k) * d + r := by
    have : (q - k) * d = q * d - k * d := Int.sub_mul q k d
    omega
  rw [hrew]
  unfold iabs
  by_cases hqk : q - k = 0
  · rw [hqk]; simp only [Int.zero_mul, Int.zero_add]; split <;> omega
  · by_cases hpos : 0 < q - k
    · have h1 : d ≤ (q - k) * d := by
        have := Int.mul_le_mul_of_nonneg_right (show (1 : Int) ≤ q - k by omega) (by omega : 0 ≤ d)
        omega
      split <;> omega
    · have hneg : q - k ≤ -1 := by omega
      have h1 : (q - k) * d ≤ -d := by
        have := Int.mul_le_mul_of_nonneg_right hneg (by omega : 0 ≤ d)
        omega
      split <;> omega

/-- Centered residue lower bound: if `x = q * d + s` with `2 * iabs s ≤ d`,
    then `iabs s ≤ iabs (x - k * d)` for all `k : Int`. -/
theorem iabs_sub_mul_ge_centered {x d s : Int} (hd : 0 < d) (hs : 2 * iabs s ≤ d)
    (hmod : ∃ q : Int, x = q * d + s) (k : Int) :
    iabs s ≤ iabs (x - k * d) := by
  rcases hmod with ⟨q, rfl⟩
  have hrew : q * d + s - k * d = (q - k) * d + s := by
    have : (q - k) * d = q * d - k * d := Int.sub_mul q k d
    omega
  rw [hrew]
  unfold iabs at hs ⊢
  by_cases hqk : q - k = 0
  · rw [hqk]; simp only [Int.zero_mul, Int.zero_add]; split <;> omega
  · by_cases hpos : 0 < q - k
    · have h1 : d ≤ (q - k) * d := by
        have := Int.mul_le_mul_of_nonneg_right (show (1 : Int) ≤ q - k by omega) (by omega : 0 ≤ d)
        omega
      split at hs <;> split <;> omega
    · have hneg : q - k ≤ -1 := by omega
      have h1 : (q - k) * d ≤ -d := by
        have := Int.mul_le_mul_of_nonneg_right hneg (by omega : 0 ≤ d)
        omega
      split at hs <;> split <;> omega

theorem int_mod_witness (a d : Int) : ∃ q : Int, a = q * d + a % d :=
  ⟨a / d, (Int.ediv_mul_add_emod a d).symm⟩

/-- Scaling invariance of `distGe` by a positive factor `c > 0`. -/
theorem distGe_of_scaled {v : Nat} {tNum : Int} {tDen tauNum tauDen c : Nat} (hc : 0 < c)
    (h : distGe v (tNum * (c : Int)) (tDen * c) tauNum tauDen) :
    distGe v tNum tDen tauNum tauDen := by
  intro k
  have hk := h k
  have hcI : (0 : Int) < (c : Int) := by omega
  have hcast : ((tDen * c : Nat) : Int) = (tDen : Int) * (c : Int) := Int.natCast_mul tDen c
  rw [hcast] at hk
  have h1 : (v : Int) * (tNum * (c : Int)) - k * ((tDen : Int) * (c : Int)) =
      ((v : Int) * tNum - k * (tDen : Int)) * (c : Int) := by
    rw [Int.sub_mul, Int.mul_assoc, Int.mul_assoc]
  rw [h1, iabs_mul, iabs_of_nonneg (by omega : (0 : Int) ≤ (c : Int))] at hk
  have h2 : (tauNum : Int) * ((tDen : Int) * (c : Int)) = ((tauNum : Int) * (tDen : Int)) * (c : Int) := by
    rw [Int.mul_assoc]
  have h3 : iabs ((v : Int) * tNum - k * (tDen : Int)) * (c : Int) * (tauDen : Int) =
      (iabs ((v : Int) * tNum - k * (tDen : Int)) * (tauDen : Int)) * (c : Int) := by
    rw [Int.mul_assoc, Int.mul_comm (c : Int) (tauDen : Int), ← Int.mul_assoc]
  rw [h2, h3] at hk
  exact Int.le_of_mul_le_mul_right hk hcI

/-! ### Section 2: Extended Euclidean Algorithm (Bezout) & Modular Inverses -/

/-- Extended Euclidean algorithm returning `(x, y)` such that `x * a + y * b = Nat.gcd a b`. -/
def bezout : Nat → Nat → Int × Int
  | 0, _ => (0, 1)
  | a + 1, b =>
      let p := bezout (b % (a + 1)) (a + 1)
      (p.2 - p.1 * ((b / (a + 1) : Nat) : Int), p.1)
termination_by a _ => a
decreasing_by exact Nat.mod_lt b (Nat.succ_pos a)

theorem bezout_spec (a b : Nat) :
    (bezout a b).1 * (a : Int) + (bezout a b).2 * (b : Int) = (Nat.gcd a b : Int) := by
  match a with
  | 0 => simp [bezout]
  | a + 1 =>
      have ih := bezout_spec (b % (a + 1)) (a + 1)
      simp only [bezout]
      have hgcd : Nat.gcd (a + 1) b = Nat.gcd (b % (a + 1)) (a + 1) := Nat.gcd_rec (a + 1) b
      rw [hgcd]
      have hdiv : (b : Int) = ((b / (a + 1) : Nat) : Int) * ((a + 1 : Nat) : Int) + ((b % (a + 1) : Nat) : Int) := by
        have hnat := Nat.div_add_mod b (a + 1)
        have hnat' : (b / (a + 1)) * (a + 1) + b % (a + 1) = b := by rw [Nat.mul_comm]; exact hnat
        have h1 : (((b / (a + 1)) * (a + 1) + b % (a + 1) : Nat) : Int) = (b : Int) := by rw [hnat']
        rw [Int.natCast_add, Int.natCast_mul] at h1
        exact h1.symm
      let p := bezout (b % (a + 1)) (a + 1)
      show (p.2 - p.1 * ((b / (a + 1) : Nat) : Int)) * ((a + 1 : Nat) : Int) + p.1 * (b : Int) =
          (Nat.gcd (b % (a + 1)) (a + 1) : Int)
      have hmul : (p.2 - p.1 * ((b / (a + 1) : Nat) : Int)) * ((a + 1 : Nat) : Int) + p.1 * (b : Int) =
          p.1 * ((b % (a + 1) : Nat) : Int) + p.2 * ((a + 1 : Nat) : Int) := by
        rw [Int.sub_mul, hdiv, Int.mul_add, Int.mul_assoc]
        omega
      rw [hmul]
      exact ih
termination_by a
decreasing_by exact Nat.mod_lt b (Nat.succ_pos a)

/-- Existence of modular inverse `u ∈ {1, ..., m - 1}` with `(c * u) % m = 1` when `gcd(c, m) = 1`. -/
theorem mod_inv_exists {c m : Nat} (hm : 2 ≤ m) (hg : Nat.gcd c m = 1) :
    ∃ u : Nat, 1 ≤ u ∧ u < m ∧ (c * u) % m = 1 := by
  have hb := bezout_spec c m
  rw [hg] at hb
  let x := (bezout c m).1
  let y := (bezout c m).2
  have hb' : x * (c : Int) + y * (m : Int) = 1 := hb
  let r : Int := x % (m : Int)
  have hm_pos : (0 : Int) < (m : Int) := by omega
  have hr0 : 0 ≤ r := Int.emod_nonneg x (by omega)
  have hrm : r < (m : Int) := Int.emod_lt_of_pos x hm_pos
  have hxr : ∃ q : Int, x = q * (m : Int) + r := int_mod_witness x (m : Int)
  rcases hxr with ⟨q, hq⟩
  have hlin : (c : Int) * r + (q * (c : Int) + y) * (m : Int) = 1 := by
    have hxc : x * (c : Int) = (q * (m : Int) + r) * (c : Int) := by rw [hq]
    rw [Int.add_mul, Int.mul_comm (q * (m : Int)) (c : Int), ← Int.mul_assoc,
        Int.mul_comm (c : Int) q] at hxc
    have h1 : (q * (c : Int) + y) * (m : Int) = q * (c : Int) * (m : Int) + y * (m : Int) :=
      Int.add_mul _ _ _
    rw [Int.mul_comm (c : Int) r]
    omega
  refine ⟨r.toNat, ?_, ?_, ?_⟩
  · have hr_ne0 : r ≠ 0 := by
      intro hr0'
      rw [hr0', Int.mul_zero, Int.zero_add] at hlin
      have hdiv : (m : Int) ∣ (1 : Int) := ⟨q * (c : Int) + y, by rw [Int.mul_comm]; exact hlin.symm⟩
      have hle := Int.le_of_dvd (by omega) hdiv
      omega
    omega
  · omega
  · have hr_eq : (r.toNat : Int) = r := by omega
    have hmul : ((c * r.toNat : Nat) : Int) = 1 + (-(q * (c : Int) + y)) * (m : Int) := by
      rw [Int.natCast_mul, hr_eq, Int.neg_mul]
      omega
    have hmod : ((c * r.toNat : Nat) : Int) % (m : Int) = 1 := by
      rw [hmul, Int.add_mul_emod_self_right]
      exact Int.emod_eq_of_lt (by omega) (by omega)
    have hcast : ((c * r.toNat % m : Nat) : Int) = ((c * r.toNat : Nat) : Int) % (m : Int) :=
      Int.natCast_emod (c * r.toNat) m
    omega

/-- Given `gcd(|p|, m) = 1` (`m ≥ 2`) and sign `s ∈ {-1, 1}`, there exists a unit `v ∈ {1, ..., m - 1}`
    with `gcd(v, m) = 1` and `v * p = K * m - s`. -/
theorem exists_unit_neg_sgn {p : Int} {m : Nat} {s : Int} (hm : 2 ≤ m)
    (hg : Nat.gcd p.natAbs m = 1) (hs : s = 1 ∨ s = -1) :
    ∃ v : Nat, 1 ≤ v ∧ v < m ∧ Nat.gcd v m = 1 ∧ ∃ K : Int, (v : Int) * p = K * (m : Int) - s := by
  rcases mod_inv_exists hm hg with ⟨u, hu1, hum, hcu⟩
  have hdiv0 : (p.natAbs : Int) * (u : Int) = ((p.natAbs * u / m : Nat) : Int) * (m : Int) + 1 := by
    have hnat := Nat.div_add_mod (p.natAbs * u) m
    rw [hcu] at hnat
    have hnat' : (p.natAbs * u / m) * m + 1 = p.natAbs * u := by rw [Nat.mul_comm]; exact hnat
    have h1 : (((p.natAbs * u / m) * m + 1 : Nat) : Int) = ((p.natAbs * u : Nat) : Int) := by rw [hnat']
    rw [Int.natCast_add, Int.natCast_mul, Int.natCast_mul] at h1
    exact h1.symm
  have hgcdu : Nat.gcd u m = 1 := by
    have h1 : Nat.gcd u m ∣ m := Nat.gcd_dvd_right u m
    have h2 : Nat.gcd u m ∣ p.natAbs * u := Nat.dvd_trans (Nat.gcd_dvd_left u m) (Nat.dvd_mul_left u p.natAbs)
    have h3 : Nat.gcd u m ∣ (p.natAbs * u) % m := (Nat.dvd_mod_iff h1).mpr h2
    rw [hcu] at h3
    exact Nat.eq_one_of_dvd_one h3
  have hgcdmu : Nat.gcd (m - u) m = 1 := by
    have h1 : Nat.gcd (m - u) m ∣ m := Nat.gcd_dvd_right (m - u) m
    have h2 : Nat.gcd (m - u) m ∣ m - u := Nat.gcd_dvd_left (m - u) m
    have hsub_dvd : Nat.gcd (m - u) m ∣ m - (m - u) := Nat.dvd_sub h1 h2
    have hu_eq : m - (m - u) = u := by omega
    rw [hu_eq] at hsub_dvd
    have h4 : Nat.gcd (m - u) m ∣ Nat.gcd u m := Nat.dvd_gcd hsub_dvd h1
    rw [hgcdu] at h4
    exact Nat.eq_one_of_dvd_one h4
  let q0 : Int := ((p.natAbs * u / m : Nat) : Int)
  have hdiv0' : (p.natAbs : Int) * (u : Int) = q0 * (m : Int) + 1 := hdiv0
  by_cases hp : 0 ≤ p
  · have hp_eq : (p.natAbs : Int) = p := by omega
    rw [hp_eq] at hdiv0'
    rcases hs with rfl | rfl
    · refine ⟨m - u, by omega, by omega, hgcdmu, ⟨p - q0, ?_⟩⟩
      have hsub : ((m - u : Nat) : Int) = (m : Int) - (u : Int) := by omega
      rw [hsub, Int.sub_mul, Int.sub_mul, Int.mul_comm (u : Int) p, hdiv0', Int.mul_comm (m : Int) p]
      omega
    · refine ⟨u, hu1, hum, hgcdu, ⟨q0, ?_⟩⟩
      rw [Int.mul_comm (u : Int) p, hdiv0']
      omega
  · have hp_eq : (p.natAbs : Int) = -p := by omega
    rw [hp_eq, Int.neg_mul] at hdiv0'
    rcases hs with rfl | rfl
    · refine ⟨u, hu1, hum, hgcdu, ⟨-q0, ?_⟩⟩
      rw [Int.mul_comm (u : Int) p, Int.neg_mul]
      omega
    · refine ⟨m - u, by omega, by omega, hgcdmu, ⟨p + q0, ?_⟩⟩
      have hsub : ((m - u : Nat) : Int) = (m : Int) - (u : Int) := by omega
      rw [hsub, Int.sub_mul, Int.add_mul, Int.mul_comm (u : Int) p, Int.mul_comm (m : Int) p]
      omega

/-- Exact gcd of a reduced pair `(a / g, b / g)` equals `1`. -/
theorem nat_gcd_div_gcd {a b : Nat} (hb : 0 < b) :
    Nat.gcd (a / Nat.gcd a b) (b / Nat.gcd a b) = 1 := by
  let g := Nat.gcd a b
  have hg : 0 < g := Nat.gcd_pos_of_pos_right a hb
  have h1 : g * (a / g) = a := Nat.mul_div_cancel' (Nat.gcd_dvd_left a b)
  have h2 : g * (b / g) = b := Nat.mul_div_cancel' (Nat.gcd_dvd_right a b)
  have h3 : g * Nat.gcd (a / g) (b / g) = g * 1 := by
    rw [← Nat.gcd_mul_left, h1, h2, Nat.mul_one]
  exact Nat.eq_of_mul_eq_mul_left hg h3

/-! ### Section 3: Finite Pigeonhole Principle & Dirichlet's Approximation Theorem -/

/-- Pure `Init`-only Pigeonhole Principle on `Nat`:
    any map `f : Nat → Nat` sending `{0, ..., m}` into `{0, ..., m - 1}` has a collision `i < j ≤ m`. -/
theorem pigeonhole_nat : ∀ (m : Nat) (f : Nat → Nat),
    (∀ i, i ≤ m → f i < m) → ∃ i j, i < j ∧ j ≤ m ∧ f i = f j
  | 0, f, hf => absurd (hf 0 (Nat.le_refl 0)) (Nat.not_lt_zero _)
  | m + 1, f, hf => by
      by_cases hhit : ∃ i, i ≤ m ∧ f i = f (m + 1)
      · rcases hhit with ⟨i, him, heq⟩
        exact ⟨i, m + 1, by omega, Nat.le_refl _, heq⟩
      · let g : Nat → Nat := fun i => if f i = m then f (m + 1) else f i
        have hg : ∀ i, i ≤ m → g i < m := by
          intro i him
          have hfi := hf i (by omega)
          have hfm := hf (m + 1) (Nat.le_refl _)
          have hne : f i ≠ f (m + 1) := fun h => hhit ⟨i, him, h⟩
          dsimp only [g]
          split
          · omega
          · omega
        rcases pigeonhole_nat m g hg with ⟨i, j, hij, hjm, hge⟩
        refine ⟨i, j, hij, by omega, ?_⟩
        have hni : f i ≠ f (m + 1) := fun h => hhit ⟨i, by omega, h⟩
        have hnj : f j ≠ f (m + 1) := fun h => hhit ⟨j, by omega, h⟩
        dsimp only [g] at hge
        split at hge <;> split at hge <;> omega

/-- Dirichlet's Approximation Theorem for every rational `a / b` (`b > 0`) and parameter `Q ≥ 1`:
    there exist `1 ≤ q ≤ Q` and `p : Int` with `gcd(|p|, q) = 1` and
    `iabs (q * a - p * b) * (Q + 1) ≤ b`. -/
theorem dirichlet_approx_rat {a : Int} {b Q : Nat} (hb : 0 < b) (hQ : 1 ≤ Q) :
    ∃ (q : Nat) (p : Int), 1 ≤ q ∧ q ≤ Q ∧ Nat.gcd p.natAbs q = 1 ∧
      iabs ((q : Int) * a - p * (b : Int)) * ((Q + 1 : Nat) : Int) ≤ (b : Int) := by
  have hunred : ∃ (q0 : Nat) (p0 : Int), 1 ≤ q0 ∧ q0 ≤ Q ∧
      iabs ((q0 : Int) * a - p0 * (b : Int)) * ((Q + 1 : Nat) : Int) ≤ (b : Int) := by
    let rem (j : Nat) : Int := ((j : Int) * a) % (b : Int)
    let quo (j : Nat) : Int := ((j : Int) * a) / (b : Int)
    have hrem_nn : ∀ j, 0 ≤ rem j := fun j => Int.emod_nonneg _ (by omega)
    have hrem_lt : ∀ j, rem j < (b : Int) := fun j => Int.emod_lt_of_pos _ (by omega)
    have hrem_eq : ∀ (j : Nat), (j : Int) * a - quo j * (b : Int) = rem j := by
      intro j
      have h := Int.ediv_mul_add_emod ((j : Int) * a) (b : Int)
      dsimp only [rem, quo]
      omega
    by_cases hlow : ∃ j, 1 ≤ j ∧ j ≤ Q ∧ rem j * ((Q + 1 : Nat) : Int) ≤ (b : Int)
    · rcases hlow with ⟨j, hj1, hjQ, hle⟩
      refine ⟨j, quo j, hj1, hjQ, ?_⟩
      rw [hrem_eq j, iabs_of_nonneg (hrem_nn j)]
      exact hle
    · by_cases hhigh : ∃ j, 1 ≤ j ∧ j ≤ Q ∧ ((b : Int) - rem j) * ((Q + 1 : Nat) : Int) ≤ (b : Int)
      · rcases hhigh with ⟨j, hj1, hjQ, hle⟩
        refine ⟨j, quo j + 1, hj1, hjQ, ?_⟩
        have hrew : (j : Int) * a - (quo j + 1) * (b : Int) = -((b : Int) - rem j) := by
          have := hrem_eq j
          rw [Int.add_mul, Int.one_mul]
          omega
        rw [hrew, iabs_neg, iabs_of_nonneg (by have := hrem_lt j; omega)]
        exact hle
      · by_cases hQ1 : Q = 1
        · subst hQ1
          have h1 : ¬ (rem 1 * 2 ≤ (b : Int)) := fun h => hlow ⟨1, by omega, by omega, h⟩
          have h2 : ¬ (((b : Int) - rem 1) * 2 ≤ (b : Int)) := fun h => hhigh ⟨1, by omega, by omega, h⟩
          omega
        · let buck (i : Nat) : Nat := ((rem (i + 1) * ((Q + 1 : Nat) : Int)) / (b : Int) - 1).toNat
          have hdiv_ge1 : ∀ i, i ≤ Q - 1 → 1 ≤ (rem (i + 1) * ((Q + 1 : Nat) : Int)) / (b : Int) := by
            intro i hi
            have h1 : ¬ (rem (i + 1) * ((Q + 1 : Nat) : Int) ≤ (b : Int)) :=
              fun h => hlow ⟨i + 1, by omega, by omega, h⟩
            have hdiv_eq := Int.mul_ediv_add_emod (rem (i + 1) * ((Q + 1 : Nat) : Int)) (b : Int)
            have hmod_lt := Int.emod_lt_of_pos (rem (i + 1) * ((Q + 1 : Nat) : Int)) (by omega : (0 : Int) < (b : Int))
            apply Classical.byContradiction
            intro hlt
            have hle0 : (rem (i + 1) * ((Q + 1 : Nat) : Int)) / (b : Int) ≤ 0 := by omega
            have hmul0 := Int.mul_le_mul_of_nonneg_left hle0 (by omega : (0 : Int) ≤ (b : Int))
            omega
          have hbuck_lt : ∀ i, i ≤ Q - 1 → buck i < Q - 1 := by
            intro i hi
            have h2 : ¬ (((b : Int) - rem (i + 1)) * ((Q + 1 : Nat) : Int) ≤ (b : Int)) :=
              fun h => hhigh ⟨i + 1, by omega, by omega, h⟩
            have hhi : rem (i + 1) * ((Q + 1 : Nat) : Int) < (Q : Int) * (b : Int) := by
              have hexp : ((b : Int) - rem (i + 1)) * ((Q + 1 : Nat) : Int) =
                  (b : Int) * ((Q + 1 : Nat) : Int) - rem (i + 1) * ((Q + 1 : Nat) : Int) :=
                Int.sub_mul _ _ _
              have hexp2 : (b : Int) * ((Q + 1 : Nat) : Int) = (Q : Int) * (b : Int) + (b : Int) := by
                rw [Int.natCast_add, Int.natCast_one, Int.mul_add, Int.mul_one, Int.mul_comm]
              omega
            have hdiv_lt : (rem (i + 1) * ((Q + 1 : Nat) : Int)) / (b : Int) < (Q : Int) := by
              have hdiv_eq := Int.mul_ediv_add_emod (rem (i + 1) * ((Q + 1 : Nat) : Int)) (b : Int)
              have hmod_nn := Int.emod_nonneg (rem (i + 1) * ((Q + 1 : Nat) : Int)) (by omega : (b : Int) ≠ 0)
              apply Classical.byContradiction
              intro hge
              have hgeQ : (Q : Int) ≤ (rem (i + 1) * ((Q + 1 : Nat) : Int)) / (b : Int) := by omega
              have hmulQ := Int.mul_le_mul_of_nonneg_left hgeQ (by omega : (0 : Int) ≤ (b : Int))
              rw [Int.mul_comm] at hmulQ
              omega
            have hge1 := hdiv_ge1 i hi
            dsimp only [buck]
            omega
          rcases pigeonhole_nat (Q - 1) buck hbuck_lt with ⟨i, j, hij, hjQ, hbeq⟩
          have hsame_q : (rem (i + 1) * ((Q + 1 : Nat) : Int)) / (b : Int) =
              (rem (j + 1) * ((Q + 1 : Nat) : Int)) / (b : Int) := by
            have h1i := hdiv_ge1 i (by omega)
            have h1j := hdiv_ge1 j hjQ
            dsimp only [buck] at hbeq
            omega
          refine ⟨j - i, quo (j + 1) - quo (i + 1), by omega, by omega, ?_⟩
          have hdiff : ((j - i : Nat) : Int) * a - (quo (j + 1) - quo (i + 1)) * (b : Int) =
              rem (j + 1) - rem (i + 1) := by
            have hj_eq := hrem_eq (j + 1)
            have hi_eq := hrem_eq (i + 1)
            have hji : ((j - i : Nat) : Int) = ((j + 1 : Nat) : Int) - ((i + 1 : Nat) : Int) := by omega
            rw [hji, Int.sub_mul, Int.sub_mul]
            omega
          rw [hdiff]
          have hdi := Int.mul_ediv_add_emod (rem (i + 1) * ((Q + 1 : Nat) : Int)) (b : Int)
          have hdj := Int.mul_ediv_add_emod (rem (j + 1) * ((Q + 1 : Nat) : Int)) (b : Int)
          have hmi0 := Int.emod_nonneg (rem (i + 1) * ((Q + 1 : Nat) : Int)) (by omega : (b : Int) ≠ 0)
          have hmi1 := Int.emod_lt_of_pos (rem (i + 1) * ((Q + 1 : Nat) : Int)) (by omega : (0 : Int) < (b : Int))
          have hmj0 := Int.emod_nonneg (rem (j + 1) * ((Q + 1 : Nat) : Int)) (by omega : (b : Int) ≠ 0)
          have hmj1 := Int.emod_lt_of_pos (rem (j + 1) * ((Q + 1 : Nat) : Int)) (by omega : (0 : Int) < (b : Int))
          have hmul_diff : (rem (j + 1) - rem (i + 1)) * ((Q + 1 : Nat) : Int) =
              rem (j + 1) * ((Q + 1 : Nat) : Int) - rem (i + 1) * ((Q + 1 : Nat) : Int) :=
            Int.sub_mul _ _ _
          have habs_mul : iabs (rem (j + 1) - rem (i + 1)) * ((Q + 1 : Nat) : Int) =
              iabs ((rem (j + 1) - rem (i + 1)) * ((Q + 1 : Nat) : Int)) := by
            rw [iabs_mul, iabs_of_nonneg (by omega : (0 : Int) ≤ ((Q + 1 : Nat) : Int))]
          rw [habs_mul, hmul_diff]
          rw [hsame_q] at hdi
          unfold iabs
          split <;> omega
  rcases hunred with ⟨q0, p0, hq0_1, hq0_Q, hle0⟩
  let g := Nat.gcd p0.natAbs q0
  have hg_pos : 0 < g := Nat.gcd_pos_of_pos_right p0.natAbs (by omega)
  have hg_dvd_q : g ∣ q0 := Nat.gcd_dvd_right p0.natAbs q0
  have hg_dvd_p : g ∣ p0.natAbs := Nat.gcd_dvd_left p0.natAbs q0
  let q := q0 / g
  have hqg : q * g = q0 := Nat.div_mul_cancel hg_dvd_q
  have hq1 : 1 ≤ q := by
    apply Classical.byContradiction
    intro h0
    have hq0 : q = 0 := Nat.eq_zero_of_not_pos (fun hp => h0 hp)
    rw [hq0, Nat.zero_mul] at hqg
    exact Nat.ne_of_lt (Nat.lt_of_lt_of_le (Nat.zero_lt_one) hq0_1) hqg
  have hqQ : q ≤ Q := by
    have h1 : q ≤ q * g := Nat.le_mul_of_pos_right q hg_pos
    rw [hqg] at h1
    exact Nat.le_trans h1 hq0_Q
  let pn : Nat := p0.natAbs / g
  let p : Int := if 0 ≤ p0 then (pn : Int) else -(pn : Int)
  have hp_abs : p.natAbs = pn := by
    dsimp only [p]
    split <;> simp
  have hpg : p * (g : Int) = p0 := by
    have hnat : pn * g = p0.natAbs := Nat.div_mul_cancel hg_dvd_p
    have hcast : ((pn * g : Nat) : Int) = (p0.natAbs : Int) := by rw [hnat]
    rw [Int.natCast_mul] at hcast
    dsimp only [p]
    split
    · omega
    · rw [Int.neg_mul]; omega
  refine ⟨q, p, hq1, hqQ, ?_, ?_⟩
  · rw [hp_abs]
    exact nat_gcd_div_gcd (by omega)
  · have hq0_cast : (q0 : Int) = (q : Int) * (g : Int) := by
      have hcast : ((q * g : Nat) : Int) = (q0 : Int) := by rw [hqg]
      rw [Int.natCast_mul] at hcast
      exact hcast.symm
    have hfac : (q0 : Int) * a - p0 * (b : Int) = ((q : Int) * a - p * (b : Int)) * (g : Int) := by
      rw [hq0_cast, ← hpg, Int.sub_mul]
      have h1 : (q : Int) * (g : Int) * a = (q : Int) * a * (g : Int) := by
        rw [Int.mul_assoc, Int.mul_comm (g : Int) a, ← Int.mul_assoc]
      have h2 : p * (g : Int) * (b : Int) = p * (b : Int) * (g : Int) := by
        rw [Int.mul_assoc, Int.mul_comm (g : Int) (b : Int), ← Int.mul_assoc]
      rw [h1, h2]
    rw [hfac, iabs_mul, iabs_of_nonneg (by omega : (0 : Int) ≤ (g : Int))] at hle0
    have hreord : iabs ((q : Int) * a - p * (b : Int)) * (g : Int) * ((Q + 1 : Nat) : Int) =
        (iabs ((q : Int) * a - p * (b : Int)) * ((Q + 1 : Nat) : Int)) * (g : Int) := by
      rw [Int.mul_assoc, Int.mul_comm (g : Int) _, ← Int.mul_assoc]
    rw [hreord] at hle0
    have hle1 : (iabs ((q : Int) * a - p * (b : Int)) * ((Q + 1 : Nat) : Int)) * 1 ≤
        (iabs ((q : Int) * a - p * (b : Int)) * ((Q + 1 : Nat) : Int)) * (g : Int) :=
      Int.mul_le_mul_of_nonneg_left (by omega) (Int.mul_nonneg (iabs_nonneg _) (by omega))
    omega

/-! ### Section 4: Theorem 1 (Primorial Spectral-Gap Theorem) -/

/-- Membership in `V_{n,k} = ({1, ..., n} \ {n - 1}) ∪ {k * (n - 1)}`. -/
def inV1 (n k v : Nat) : Prop :=
  (1 ≤ v ∧ v ≤ n ∧ v ≠ n - 1) ∨ v = k * (n - 1)

/-- `c = c_1(m)` is the smallest integer `≥ 2` coprime to `m`. -/
def isFirstUnit (m c : Nat) : Prop :=
  2 ≤ c ∧ Nat.gcd c m = 1 ∧ ∀ v, 2 ≤ v → v < c → Nat.gcd v m ≠ 1

/-- For `m ≥ 4`, `c_1(m) ≤ m - 1` because `gcd(m - 1, m) = 1`. -/
theorem firstUnit_le_pred {m c : Nat} (hm : 4 ≤ m) (hc : isFirstUnit m c) : c ≤ m - 1 := by
  have hgcd : Nat.gcd (m - 1) m = 1 := by
    have h1 : Nat.gcd (m - 1) m ∣ m := Nat.gcd_dvd_right (m - 1) m
    have h2 : Nat.gcd (m - 1) m ∣ m - 1 := Nat.gcd_dvd_left (m - 1) m
    have h3 : Nat.gcd (m - 1) m ∣ m - (m - 1) := Nat.dvd_sub h1 h2
    have h4 : m - (m - 1) = 1 := by omega
    rw [h4] at h3
    exact Nat.eq_one_of_dvd_one h3
  apply Classical.byContradiction
  intro hgt
  exact hc.2.2 (m - 1) (by omega) (by omega) hgcd

/-- For every even `n ≥ 6`, `m = n - 1` is odd, so `c_1(m) = 2` and both `k`-ranges in Theorem 1 are empty. -/
theorem thm1_even_vacuous {n : Nat} (hn : 6 ≤ n) (heven : n % 2 = 0) :
    isFirstUnit (n - 1) 2 ∧ ∀ k, ¬ (2 ≤ k ∧ k < 2) := by
  refine ⟨⟨Nat.le_refl 2, ?_, fun v hv1 hv2 => by omega⟩, fun k hk => by omega⟩
  have hodd : (n - 1) % 2 = 1 := by omega
  rw [Nat.gcd_rec, hodd]
  decide

/-- Exact spectral gap coprimality: if `c` is prime (`≥ 2`, no nontrivial divisors) and `1 ≤ k < c`,
    then `gcd(k, k * (n - 1) + c) = 1` and `k * (n - 1) + c = k * n + (c - k)`. -/
theorem thm1_spectral_gap_coprime {n k c : Nat} (hn : 5 ≤ n) (hk1 : 1 ≤ k) (hkc : k < c)
    (hprime : ∀ d, 2 ≤ d → d < c → ¬ (d ∣ c)) :
    Nat.gcd k (k * (n - 1) + c) = 1 ∧ k * (n - 1) + c = k * n + (c - k) := by
  constructor
  · let g := Nat.gcd k (k * (n - 1) + c)
    have hg_k : g ∣ k := Nat.gcd_dvd_left k _
    have hg_sum : g ∣ k * (n - 1) + c := Nat.gcd_dvd_right k _
    have hg_km : g ∣ k * (n - 1) := Nat.dvd_trans hg_k (Nat.dvd_mul_right k (n - 1))
    have hg_c : g ∣ c := by
      have hsub := Nat.dvd_sub hg_sum hg_km
      have heq : k * (n - 1) + c - k * (n - 1) = c := by omega
      rw [heq] at hsub
      exact hsub
    have hg_le_k : g ≤ k := Nat.le_of_dvd (by omega) hg_k
    have hg_pos : 0 < g := Nat.gcd_pos_of_pos_left _ (by omega)
    apply Classical.byContradiction
    intro hne1
    exact hprime g (by omega) (by omega) hg_c
  · have : k * n = k * (n - 1) + k := by
      have hn1 : n = (n - 1) + 1 := by omega
      conv => lhs; rw [hn1]
      rw [Nat.mul_add, Nat.mul_one]
    omega

/-- Helper: if `m * tNum = p * tDen + d` with `d ≠ 0`, `v * p = K * m - s` (`s ∈ {-1, 1}`),
    and `s * d > 0` (so `iabs d = s * d`), and `v * iabs d < tDen`, then
    `distGt v tNum tDen tauNum tauDen` forces `v * iabs d * tauDen < (tauDen - m * tauNum) * tDen`. -/
theorem unit_close_bound {v m tDen tauNum tauDen : Nat} {tNum p d K s : Int}
    (hm : 4 ≤ m)
    (hs : s = 1 ∨ s = -1)
    (hmt : (m : Int) * tNum = p * (tDen : Int) + d)
    (hvp : (v : Int) * p = K * (m : Int) - s)
    (hsd : 0 < s * d)
    (hsmall : (v : Int) * iabs d < (tDen : Int))
    (hgt : distGt v tNum tDen tauNum tauDen) :
    (v : Int) * iabs d * (tauDen : Int) < ((tauDen : Int) - (m : Int) * (tauNum : Int)) * (tDen : Int) := by
  have hk := hgt K
  -- Multiply by `m > 0`: `m * (v * tNum - K * tDen) = v * (p * tDen + d) - m * K * tDen = -s * tDen + v * d`
  have hmI : (0 : Int) < (m : Int) := by omega
  have hident : (m : Int) * ((v : Int) * tNum - K * (tDen : Int)) = -(s * (tDen : Int)) + (v : Int) * d := by
    rw [Int.mul_sub, ← Int.mul_assoc, Int.mul_comm (m : Int) (v : Int), Int.mul_assoc, hmt,
        Int.mul_add, ← Int.mul_assoc, hvp, Int.sub_mul]
    have h1 : K * (m : Int) * (tDen : Int) = (m : Int) * (K * (tDen : Int)) := by
      rw [Int.mul_comm K (m : Int), Int.mul_assoc]
    omega
  have habs_sd : iabs (-(s * (tDen : Int)) + (v : Int) * d) = (tDen : Int) - (v : Int) * iabs d := by
    rcases hs with rfl | rfl
    · have hdpos : 0 < d := by omega
      rw [iabs_of_nonneg (by omega : 0 ≤ d)] at hsmall ⊢
      have hneg : -(1 * (tDen : Int)) + (v : Int) * d < 0 := by omega
      rw [iabs_of_neg hneg]; omega
    · have hdneg : d < 0 := by omega
      rw [iabs_of_neg hdneg, Int.mul_neg] at hsmall ⊢
      have hpos : 0 ≤ -((-1) * (tDen : Int)) + (v : Int) * d := by omega
      rw [iabs_of_nonneg hpos]; omega
  -- Multiply `hk` on the left by `m > 0`
  have hkm := Int.mul_lt_mul_of_pos_left hk hmI
  have hlhs : (m : Int) * ((tauNum : Int) * (tDen : Int)) = ((m : Int) * (tauNum : Int)) * (tDen : Int) := by
    rw [Int.mul_assoc]
  have hrhs : (m : Int) * (iabs ((v : Int) * tNum - K * (tDen : Int)) * (tauDen : Int)) =
      iabs ((m : Int) * ((v : Int) * tNum - K * (tDen : Int))) * (tauDen : Int) := by
    rw [← Int.mul_assoc, iabs_mul, iabs_of_nonneg (by omega : (0 : Int) ≤ (m : Int))]
  rw [hlhs, hrhs, hident, habs_sd, Int.sub_mul] at hkm
  rw [Int.sub_mul, Int.mul_comm (tauDen : Int) (tDen : Int)]
  omega

/-- Helper: when `p = K * m - s` (`v = 1`), speed `m + 1` obeys the same bound with `v` replaced by `m + 1`. -/
theorem unit_one_shift_bound {m tDen tauNum tauDen : Nat} {tNum p d K s : Int}
    (hm : 4 ≤ m)
    (hs : s = 1 ∨ s = -1)
    (hmt : (m : Int) * tNum = p * (tDen : Int) + d)
    (hp1 : p = K * (m : Int) - s)
    (hsd : 0 < s * d)
    (hsmall : ((m + 1 : Nat) : Int) * iabs d < (tDen : Int))
    (hgt : distGt (m + 1) tNum tDen tauNum tauDen) :
    ((m + 1 : Nat) : Int) * iabs d * (tauDen : Int) < ((tauDen : Int) - (m : Int) * (tauNum : Int)) * (tDen : Int) := by
  have hk := hgt (K + p)
  have hmI : (0 : Int) < (m : Int) := by omega
  have hident : (m : Int) * (((m + 1 : Nat) : Int) * tNum - (K + p) * (tDen : Int)) =
      -(s * (tDen : Int)) + ((m + 1 : Nat) : Int) * d := by
    rw [Int.mul_sub, ← Int.mul_assoc, Int.mul_comm (m : Int) ((m + 1 : Nat) : Int), Int.mul_assoc, hmt,
        Int.mul_add, Int.natCast_add, Int.natCast_one, Int.add_mul, Int.one_mul,
        Int.add_mul K p (tDen : Int), Int.mul_add (m : Int)]
    have h2 : p * (tDen : Int) = K * (m : Int) * (tDen : Int) - s * (tDen : Int) := by
      rw [hp1, Int.sub_mul]
    have h3 : (m : Int) * (K * (tDen : Int)) = K * (m : Int) * (tDen : Int) := by
      rw [← Int.mul_assoc, Int.mul_comm (m : Int) K]
    have h4 : (m : Int) * p * (tDen : Int) = (m : Int) * (p * (tDen : Int)) := Int.mul_assoc _ _ _
    omega
  have habs_sd : iabs (-(s * (tDen : Int)) + ((m + 1 : Nat) : Int) * d) =
      (tDen : Int) - ((m + 1 : Nat) : Int) * iabs d := by
    rcases hs with rfl | rfl
    · have hdpos : 0 < d := by omega
      rw [iabs_of_nonneg (by omega : 0 ≤ d)] at hsmall ⊢
      have hneg : -(1 * (tDen : Int)) + ((m + 1 : Nat) : Int) * d < 0 := by omega
      rw [iabs_of_neg hneg]; omega
    · have hdneg : d < 0 := by omega
      rw [iabs_of_neg hdneg, Int.mul_neg] at hsmall ⊢
      have hpos : 0 ≤ -((-1) * (tDen : Int)) + ((m + 1 : Nat) : Int) * d := by omega
      rw [iabs_of_nonneg hpos]; omega
  have hkm := Int.mul_lt_mul_of_pos_left hk hmI
  have hlhs : (m : Int) * ((tauNum : Int) * (tDen : Int)) = ((m : Int) * (tauNum : Int)) * (tDen : Int) := by
    rw [Int.mul_assoc]
  have hrhs : (m : Int) * (iabs (((m + 1 : Nat) : Int) * tNum - (K + p) * (tDen : Int)) * (tauDen : Int)) =
      iabs ((m : Int) * (((m + 1 : Nat) : Int) * tNum - (K + p) * (tDen : Int))) * (tauDen : Int) := by
    rw [← Int.mul_assoc, iabs_mul, iabs_of_nonneg (by omega : (0 : Int) ≤ (m : Int))]
  rw [hlhs, hrhs, hident, habs_sd, Int.sub_mul] at hkm
  rw [Int.sub_mul, Int.mul_comm (tauDen : Int) (tDen : Int)]
  omega

/-- Theorem 1 (Upper Bound, universal for ALL `n ≥ 5`, `2 ≤ k < c_1(n - 1)`, and EVERY rational `t`):
    With `tau = max(1/(n+1), k/(k*(n-1)+c))`, no rational `tNum / tDen` exceeds `tau` on all of `V_{n,k}`. -/
theorem thm1_upper {n k c : Nat} (hn : 5 ≤ n) (hc : isFirstUnit (n - 1) c)
    (hk2 : 2 ≤ k) (hkc : k < c)
    {tNum : Int} {tDen : Nat} (hb : 0 < tDen) :
    let tauNum := if 2 * k ≤ c then 1 else k
    let tauDen := if 2 * k ≤ c then n + 1 else k * (n - 1) + c
    ∃ v, inV1 n k v ∧ distLe v tNum tDen tauNum tauDen := by
  let m := n - 1
  have hm4 : 4 ≤ m := by omega
  have hc_le : c ≤ m - 1 := firstUnit_le_pred hm4 hc
  let tauNum := if 2 * k ≤ c then 1 else k
  let tauDen := if 2 * k ≤ c then n + 1 else k * m + c
  have htauD_pos : 0 < tauDen := by dsimp only [tauDen]; split <;> omega
  -- Key two inequalities on `tau = tauNum / tauDen`:
  -- (A) `1 / (n + 1) ≤ tau`, i.e., `tauDen ≤ tauNum * (n + 1)`
  have htau_ge_dir : (tauDen : Int) ≤ (tauNum : Int) * ((n + 1 : Nat) : Int) := by
    dsimp only [tauNum, tauDen, m]
    split
    · omega
    · rename_i hgt
      have h1 : k * (n + 1) = k * (n - 1) + 2 * k := by
        have hn2 : n + 1 = (n - 1) + 2 := by omega
        conv => lhs; rw [hn2]
        rw [Nat.mul_add, Nat.mul_comm k 2]
      have hle : k * (n - 1) + c ≤ k * (n + 1) := by omega
      have hcast : ((k * (n - 1) + c : Nat) : Int) ≤ ((k * (n + 1) : Nat) : Int) :=
        Int.ofNat_le.mpr hle
      rw [Int.natCast_mul] at hcast
      exact hcast
  -- (B) `k / (k * m + c) ≤ tau`, i.e., `k * tauDen ≤ tauNum * (k * m + c)`, i.e. `k * (tauDen - m * tauNum) ≤ c * tauNum`
  have htau_ge_gap : (k : Int) * ((tauDen : Int) - (m : Int) * (tauNum : Int)) ≤ (c : Int) * (tauNum : Int) := by
    dsimp only [tauNum, tauDen, m]
    split
    · rename_i hle
      have h1 : ((n + 1 : Nat) : Int) - ((n - 1 : Nat) : Int) * 1 = 2 := by omega
      rw [Int.natCast_one, h1]
      omega
    · have h1 : ((k * (n - 1) + c : Nat) : Int) - ((n - 1 : Nat) : Int) * (k : Int) = (c : Int) := by
        rw [Int.natCast_add, Int.natCast_mul, Int.mul_comm]
        omega
      rw [h1, Int.mul_comm]
      exact Int.le_refl _
  apply Classical.byContradiction
  intro hno
  have hall : ∀ v, inV1 n k v → distGt v tNum tDen tauNum tauDen := by
    intro v hv
    apply Classical.byContradiction
    intro hng
    exact hno ⟨v, hv, distLe_of_not_distGt hng⟩
  -- Apply Dirichlet's approximation theorem with `Q = n`
  rcases dirichlet_approx_rat (a := tNum) (b := tDen) (Q := n) hb (by omega) with
    ⟨q, p, hq1, hqn, hgpq, hdir⟩
  -- Show `q = m` (otherwise `q ∈ V_{n,k}` and `distLe q` contradicts `hall q`)
  have hqm : q = m := by
    apply Classical.byContradiction
    intro hne
    have hqin : inV1 n k q := Or.inl ⟨hq1, hqn, hne⟩
    have hqgt := hall q hqin p
    have h1 := Int.mul_le_mul_of_nonneg_left htau_ge_dir (iabs_nonneg ((q : Int) * tNum - p * (tDen : Int)))
    have h2 := Int.mul_le_mul_of_nonneg_right hdir (by omega : (0 : Int) ≤ (tauNum : Int))
    have h3 : iabs ((q : Int) * tNum - p * (tDen : Int)) * ((tauNum : Int) * ((n + 1 : Nat) : Int)) =
        (iabs ((q : Int) * tNum - p * (tDen : Int)) * ((n + 1 : Nat) : Int)) * (tauNum : Int) := by
      rw [Int.mul_comm (tauNum : Int) ((n + 1 : Nat) : Int), ← Int.mul_assoc]
    rw [h3] at h1
    have h4 : (tDen : Int) * (tauNum : Int) = (tauNum : Int) * (tDen : Int) := Int.mul_comm _ _
    omega
  subst hqm
  let d : Int := (m : Int) * tNum - p * (tDen : Int)
  have hmt : (m : Int) * tNum = p * (tDen : Int) + d := by dsimp only [d]; omega
  have hd_dir : iabs d * ((n + 1 : Nat) : Int) ≤ (tDen : Int) := hdir
  -- `d ≠ 0`, otherwise `k * m` has distance `0`
  have hd_ne0 : d ≠ 0 := by
    intro hd0
    have hkm_gt := hall (k * m) (Or.inr rfl) ((k : Int) * p)
    have hkm_zero : ((k * m : Nat) : Int) * tNum - ((k : Int) * p) * (tDen : Int) = (k : Int) * d := by
      rw [Int.natCast_mul, Int.mul_assoc, hmt, Int.mul_add, Int.mul_assoc]
      omega
    rw [hkm_zero, hd0, Int.mul_zero] at hkm_gt
    have hz : iabs 0 = 0 := by unfold iabs; simp
    rw [hz, Int.zero_mul] at hkm_gt
    have hpos : 0 < (tauNum : Int) * (tDen : Int) := by
      dsimp only [tauNum]
      split
      · omega
      · exact Int.mul_pos (by omega) (by omega)
    omega
  -- Choose sign `s = 1` if `d > 0` else `-1`
  let s : Int := if 0 < d then 1 else -1
  have hs : s = 1 ∨ s = -1 := by by_cases h : 0 < d <;> simp [s, h]
  have hsd : 0 < s * d := by by_cases h : 0 < d <;> simp [s, h] <;> omega
  rcases exists_unit_neg_sgn (by omega : 2 ≤ m) hgpq hs with ⟨v, hv1, hvm, hgv, K, hvp⟩
  -- Establish `(c : Int) * iabs d * tauDen < (tauDen - m * tauNum) * tDen` in both cases `v = 1` and `v ≥ 2`
  have hc_bound : (c : Int) * iabs d * (tauDen : Int) < ((tauDen : Int) - (m : Int) * (tauNum : Int)) * (tDen : Int) := by
    by_cases hv_one : v = 1
    · subst hv_one
      have hp1 : p = K * (m : Int) - s := by rw [Int.natCast_one, Int.one_mul] at hvp; exact hvp
      have hsmall : ((m + 1 : Nat) : Int) * iabs d < (tDen : Int) := by
        have h1 : ((m + 1 : Nat) : Int) * iabs d = iabs d * ((m + 1 : Nat) : Int) := Int.mul_comm _ _
        have h2 : iabs d * ((m + 1 : Nat) : Int) < iabs d * ((n + 1 : Nat) : Int) := by
          have hd_pos : 0 < iabs d := by unfold iabs; split <;> omega
          exact Int.mul_lt_mul_of_pos_left (by omega) hd_pos
        omega
      have hnin : inV1 n k (m + 1) := Or.inl ⟨by omega, by omega, by omega⟩
      have hshift := unit_one_shift_bound hm4 hs hmt hp1 hsd hsmall (hall (m + 1) hnin)
      have hcle : (c : Int) * iabs d * (tauDen : Int) ≤ ((m + 1 : Nat) : Int) * iabs d * (tauDen : Int) := by
        have h1 := Int.mul_le_mul_of_nonneg_right (show (c : Int) ≤ ((m + 1 : Nat) : Int) by omega) (iabs_nonneg d)
        exact Int.mul_le_mul_of_nonneg_right h1 (by omega : (0 : Int) ≤ (tauDen : Int))
      omega
    · have hv2 : 2 ≤ v := by omega
      have hcv : c ≤ v := by
        apply Classical.byContradiction
        intro hlt
        exact hc.2.2 v hv2 (by omega) hgv
      have hsmall : (v : Int) * iabs d < (tDen : Int) := by
        have h1 : (v : Int) * iabs d = iabs d * (v : Int) := Int.mul_comm _ _
        have h2 : iabs d * (v : Int) < iabs d * ((n + 1 : Nat) : Int) := by
          have hd_pos : 0 < iabs d := by unfold iabs; split <;> omega
          exact Int.mul_lt_mul_of_pos_left (by omega) hd_pos
        omega
      have hvin : inV1 n k v := Or.inl ⟨by omega, by omega, by omega⟩
      have hub := unit_close_bound hm4 hs hmt hvp hsd hsmall (hall v hvin)
      have hcle : (c : Int) * iabs d * (tauDen : Int) ≤ (v : Int) * iabs d * (tauDen : Int) := by
        have h1 := Int.mul_le_mul_of_nonneg_right (show (c : Int) ≤ (v : Int) by omega) (iabs_nonneg d)
        exact Int.mul_le_mul_of_nonneg_right h1 (by omega : (0 : Int) ≤ (tauDen : Int))
      omega
  -- Contradict `hall (k * m)` at integer `k * p`!
  have hkm_gt := hall (k * m) (Or.inr rfl) ((k : Int) * p)
  have hkm_eq : ((k * m : Nat) : Int) * tNum - ((k : Int) * p) * (tDen : Int) = (k : Int) * d := by
    rw [Int.natCast_mul, Int.mul_assoc, hmt, Int.mul_add, Int.mul_assoc]
    omega
  rw [hkm_eq, iabs_mul, iabs_of_nonneg (by omega : (0 : Int) ≤ (k : Int))] at hkm_gt
  -- Multiply `hkm_gt` by `c > 0` and `hc_bound` by `k > 0`
  have hc_pos : (0 : Int) < (c : Int) := by omega
  have hk_pos : (0 : Int) < (k : Int) := by omega
  have h1 := Int.mul_lt_mul_of_pos_left hkm_gt hc_pos
  have h2 := Int.mul_lt_mul_of_pos_left hc_bound hk_pos
  have h3 := Int.mul_le_mul_of_nonneg_right htau_ge_gap (by omega : (0 : Int) ≤ (tDen : Int))
  -- Compare `(c * (k * iabs d * tauDen)) = (k * (c * iabs d * tauDen))`
  have heq_mid : (c : Int) * ((k : Int) * iabs d * (tauDen : Int)) =
      (k : Int) * ((c : Int) * iabs d * (tauDen : Int)) := by
    rw [← Int.mul_assoc, ← Int.mul_assoc, ← Int.mul_assoc, ← Int.mul_assoc, Int.mul_comm (c : Int) (k : Int)]
  have heq_lhs : (c : Int) * ((tauNum : Int) * (tDen : Int)) = ((c : Int) * (tauNum : Int)) * (tDen : Int) := by
    rw [Int.mul_assoc]
  have heq_rhs : (k : Int) * (((tauDen : Int) - (m : Int) * (tauNum : Int)) * (tDen : Int)) =
      ((k : Int) * ((tauDen : Int) - (m : Int) * (tauNum : Int))) * (tDen : Int) := by
    rw [Int.mul_assoc]
  rw [heq_lhs, heq_mid] at h1
  rw [heq_rhs] at h2
  omega

/-- Theorem 1 (Lower Bound, Tight Regime `2 ≤ k ≤ c / 2`): attained at `t* = 1 / (n + 1)`. -/
theorem thm1_lower_tight {n k c : Nat} (hn : 5 ≤ n) (hc : isFirstUnit (n - 1) c)
    (hk2 : 2 ≤ k) (hkle : 2 * k ≤ c) :
    ∀ v, inV1 n k v → distGe v 1 (n + 1) 1 (n + 1) := by
  have hm4 : 4 ≤ n - 1 := by omega
  have hc_le : c ≤ n - 2 := firstUnit_le_pred hm4 hc
  intro v hv l
  rw [Int.natCast_one, Int.one_mul]
  rcases hv with ⟨hv1, hvn, _⟩ | rfl
  · have hmod : ∃ q : Int, (v : Int) * 1 = q * ((n + 1 : Nat) : Int) + (v : Int) := ⟨0, by omega⟩
    have hge := iabs_sub_mul_ge_of_rem (by omega : (0 : Int) < ((n + 1 : Nat) : Int))
      (by omega : (0 : Int) ≤ (v : Int)) (by omega : (v : Int) < ((n + 1 : Nat) : Int)) hmod l
    have h1 : 1 ≤ iabs ((v : Int) * 1 - l * ((n + 1 : Nat) : Int)) := by omega
    have := Int.mul_le_mul_of_nonneg_right h1 (by omega : (0 : Int) ≤ ((n + 1 : Nat) : Int))
    omega
  · -- `k * (n - 1) = k * (n + 1) - 2 * k = (k - 1) * (n + 1) + (n + 1 - 2 * k)`
    have hrem : ((k * (n - 1) : Nat) : Int) * 1 =
        ((k - 1 : Nat) : Int) * ((n + 1 : Nat) : Int) + ((n + 1 - 2 * k : Nat) : Int) := by
      have hnat : k * (n - 1) = (k - 1) * (n + 1) + (n + 1 - 2 * k) := by
        have h1 : k * (n - 1) + 2 * k = k * (n + 1) := by
          have : (n - 1) + 2 = n + 1 := by omega
          calc k * (n - 1) + 2 * k = k * (n - 1) + k * 2 := by rw [Nat.mul_comm 2 k]
            _ = k * ((n - 1) + 2) := (Nat.mul_add k (n - 1) 2).symm
            _ = k * (n + 1) := by rw [this]
        have h2 : k * (n + 1) = (k - 1) * (n + 1) + (n + 1) := by
          have : k = (k - 1) + 1 := by omega
          conv => lhs; rw [this]
          rw [Nat.add_mul, Nat.one_mul]
        omega
      rw [Int.mul_one]
      have hcast : ((k * (n - 1) : Nat) : Int) = (((k - 1) * (n + 1) + (n + 1 - 2 * k) : Nat) : Int) := by rw [hnat]
      rw [Int.natCast_add, Int.natCast_mul] at hcast
      exact hcast
    have hge := iabs_sub_mul_ge_of_rem (by omega : (0 : Int) < ((n + 1 : Nat) : Int))
      (by omega : (0 : Int) ≤ ((n + 1 - 2 * k : Nat) : Int))
      (by omega : ((n + 1 - 2 * k : Nat) : Int) < ((n + 1 : Nat) : Int))
      ⟨((k - 1 : Nat) : Int), hrem⟩ l
    have h1 : 1 ≤ iabs (((k * (n - 1) : Nat) : Int) * 1 - l * ((n + 1 : Nat) : Int)) := by omega
    have := Int.mul_le_mul_of_nonneg_right h1 (by omega : (0 : Int) ≤ ((n + 1 : Nat) : Int))
    omega

/-- Theorem 1 (Lower Bound, Barely-Lonely Regime `c / 2 < k < c`):
    For `u ∈ {1, ..., m - 1}` with `(c * u) % m = 1`, at `t* = (u*(k*m+c) - 1) / (m*(k*m+c))`,
    every `v ∈ V_{n,k}` satisfies `distGe v t* (k / (k*m + c))`, with exact attainment at `v = k*m` and `v = c`. -/
theorem thm1_lower_blr {n k c u : Nat} (hn : 5 ≤ n) (hc : isFirstUnit (n - 1) c)
    (hgt : c < 2 * k) (hkc : k < c) (hcu : (c * u) % (n - 1) = 1) :
    let m := n - 1
    let D := k * m + c
    let tNum : Int := (u : Int) * (D : Int) - 1
    let tDen : Nat := m * D
    (∀ v, inV1 n k v → distGe v tNum tDen k D) ∧
      distLe (k * m) tNum tDen k D ∧ distLe c tNum tDen k D := by
  let m := n - 1
  have hm4 : 4 ≤ m := by omega
  have hc3 : 3 ≤ c := by omega
  have hk2 : 2 ≤ k := by omega
  have hc_le : c ≤ m - 1 := firstUnit_le_pred hm4 hc
  let D := k * m + c
  have hD_pos : 0 < D := by dsimp only [D]; omega
  let tNum : Int := (u : Int) * (D : Int) - 1
  let tDen : Nat := m * D
  have htDen_pos : 0 < tDen := Nat.mul_pos (by omega) hD_pos
  have htDen_cast : (tDen : Int) = (m : Int) * (D : Int) := Int.natCast_mul m D
  refine ⟨?_, ?_, ?_⟩
  · intro v hv l
    -- Reduce `distGe v tNum tDen k D` to `k * m ≤ iabs (v * tNum - l * (m * D))`
    suffices hcore : (k : Int) * (m : Int) ≤ iabs ((v : Int) * tNum - l * (tDen : Int)) by
      have := Int.mul_le_mul_of_nonneg_right hcore (by omega : (0 : Int) ≤ (D : Int))
      rw [htDen_cast, ← Int.mul_assoc]
      exact this
    rcases hv with ⟨hv1, hvn, hvm_ne⟩ | rfl
    · -- Write `v * u = q * m + r` with `0 ≤ r < m`. Note `r ≠ 0` since `1 ≤ v ≤ m + 1`, `v ≠ m`, `gcd(u, m) = 1`.
      have hgu : Nat.gcd u m = 1 := by
        have h1 : Nat.gcd u m ∣ m := Nat.gcd_dvd_right u m
        have h2 : Nat.gcd u m ∣ c * u := Nat.dvd_trans (Nat.gcd_dvd_left u m) (Nat.dvd_mul_left u c)
        have h3 : Nat.gcd u m ∣ (c * u) % m := (Nat.dvd_mod_iff h1).mpr h2
        rw [hcu] at h3
        exact Nat.eq_one_of_dvd_one h3
      let r : Nat := (v * u) % m
      let q : Nat := (v * u) / m
      have hvu : (v : Int) * (u : Int) = (q : Int) * (m : Int) + (r : Int) := by
        have hnat := Nat.div_add_mod (v * u) m
        have hnat' : q * m + r = v * u := by rw [Nat.mul_comm]; exact hnat
        have hcast : ((q * m + r : Nat) : Int) = ((v * u : Nat) : Int) := by rw [hnat']
        rw [Int.natCast_add, Int.natCast_mul, Int.natCast_mul] at hcast
        exact hcast.symm
      have hr_lt : r < m := Nat.mod_lt (v * u) (by omega)
      have hr_ne0 : r ≠ 0 := by
        intro hr0
        have hm_dvd_vu : m ∣ v * u := Nat.dvd_of_mod_eq_zero hr0
        have hcop : Nat.Coprime m u := by rw [Nat.Coprime, Nat.gcd_comm]; exact hgu
        have hm_dvd_v : m ∣ v := hcop.dvd_of_dvd_mul_right hm_dvd_vu
        rcases hm_dvd_v with ⟨t, ht⟩
        have ht0 : t ≠ 0 := by intro h; rw [h, Nat.mul_zero] at ht; omega
        have ht1 : t ≠ 1 := by intro h; rw [h, Nat.mul_one] at ht; exact hvm_ne ht
        have ht2 : 2 ≤ t := by omega
        have hge2m : 2 * m ≤ v := by
          have := Nat.mul_le_mul_left m ht2
          rw [Nat.mul_comm] at this
          omega
        omega
      -- `v * tNum = q * (m * D) + (r * D - v)`
      have hvt : (v : Int) * tNum = (q : Int) * (tDen : Int) + ((r : Int) * (D : Int) - (v : Int)) := by
        dsimp only [tNum]
        rw [Int.mul_sub, Int.mul_one, ← Int.mul_assoc, hvu, Int.add_mul, htDen_cast, Int.mul_assoc]
        omega
      have hs0 : 0 < (r : Int) * (D : Int) - (v : Int) := by
        have h1 : 1 * (D : Int) ≤ (r : Int) * (D : Int) :=
          Int.mul_le_mul_of_nonneg_right (by omega) (by omega)
        have hD_big : (v : Int) < (D : Int) := by
          have : 2 * m ≤ k * m := Nat.mul_le_mul_right m hk2
          dsimp only [D]; omega
        omega
      have hsm : (r : Int) * (D : Int) - (v : Int) < (tDen : Int) := by
        rw [htDen_cast]
        have h1 : (r : Int) * (D : Int) ≤ ((m - 1 : Nat) : Int) * (D : Int) :=
          Int.mul_le_mul_of_nonneg_right (by omega) (by omega)
        have h2 : ((m - 1 : Nat) : Int) * (D : Int) < (m : Int) * (D : Int) :=
          Int.mul_lt_mul_of_pos_right (by omega) (by omega)
        omega
      have hrem := iabs_sub_mul_ge_of_rem (by omega : (0 : Int) < (tDen : Int))
        (by omega : 0 ≤ (r : Int) * (D : Int) - (v : Int)) hsm ⟨(q : Int), hvt⟩ l
      -- Show `k * m ≤ r * D - v` AND `k * m ≤ m * D - (r * D - v)`!
      have h_lo : (k : Int) * (m : Int) ≤ (r : Int) * (D : Int) - (v : Int) := by
        by_cases hr1 : r = 1
        · -- `v * u ≡ 1 (mod m)` and `c * u ≡ 1 (mod m)` forces `v ≡ c (mod m)`, hence `v = c`!
          have hvc_mod : v % m = c % m := by
            have h1 : (v * u) % m = (c * u) % m := by rw [hcu]; exact hr1
            have hsub : m ∣ (if c ≤ v then v - c else c - v) * u := by
              by_cases hcv : c ≤ v
              · simp only [hcv, ↓reduceIte, Nat.sub_mul]
                exact Nat.dvd_of_mod_eq_zero (by
                  have hle : c * u ≤ v * u := Nat.mul_le_mul_right u hcv
                  have := Nat.div_add_mod (v * u) m
                  have := Nat.div_add_mod (c * u) m
                  have hd1 : (v * u - c * u) = m * (v * u / m - c * u / m) := by
                    rw [Nat.mul_sub]
                    omega
                  rw [hd1, Nat.mul_mod_right])
              · simp only [hcv, ↓reduceIte, Nat.sub_mul]
                exact Nat.dvd_of_mod_eq_zero (by
                  have hle : v * u ≤ c * u := Nat.mul_le_mul_right u (by omega)
                  have := Nat.div_add_mod (v * u) m
                  have := Nat.div_add_mod (c * u) m
                  have hd1 : (c * u - v * u) = m * (c * u / m - v * u / m) := by
                    rw [Nat.mul_sub]
                    omega
                  rw [hd1, Nat.mul_mod_right])
            have hcop : Nat.Coprime m u := by rw [Nat.Coprime, Nat.gcd_comm]; exact hgu
            have hmdvd := hcop.dvd_of_dvd_mul_right hsub
            by_cases hcv : c ≤ v
            · simp only [hcv, ↓reduceIte] at hmdvd
              rcases hmdvd with ⟨t, ht⟩
              have hv_eq : v = c + m * t := by omega
              rw [hv_eq, Nat.add_mul_mod_self_left]
            · simp only [hcv, ↓reduceIte] at hmdvd
              rcases hmdvd with ⟨t, ht⟩
              have hc_eq : c = v + m * t := by omega
              rw [hc_eq, Nat.add_mul_mod_self_left]
          have hvc : v = c := by
            have hcm : c % m = c := Nat.mod_eq_of_lt (by omega)
            rw [hcm] at hvc_mod
            by_cases hvm' : v < m
            · rw [Nat.mod_eq_of_lt hvm'] at hvc_mod; exact hvc_mod
            · have hvn' : v = m + 1 := by omega
              rw [hvn'] at hvc_mod
              have h1 : (m + 1) % m = 1 := by
                have : (m + 1) % m = (1 + m * 1) % m := by congr 1; omega
                rw [this, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]
              omega
          rw [hr1, hvc]
          have hD_def : (D : Int) = (k : Int) * (m : Int) + (c : Int) := by
            dsimp only [D]; rw [Int.natCast_add, Int.natCast_mul]
          omega
        · -- `r ≥ 2`: `r * D - v ≥ 2 * (k * m + c) - (m + 1) ≥ k * m`
          have hr2 : 2 ≤ r := by omega
          have h1 : 2 * (D : Int) ≤ (r : Int) * (D : Int) :=
            Int.mul_le_mul_of_nonneg_right (by omega) (by omega)
          have hD_def : (D : Int) = (k : Int) * (m : Int) + (c : Int) := by
            dsimp only [D]; rw [Int.natCast_add, Int.natCast_mul]
          have hkm_ge : (m : Int) ≤ (k : Int) * (m : Int) := by
            have := Int.mul_le_mul_of_nonneg_right (show (1 : Int) ≤ (k : Int) by omega) (by omega : (0 : Int) ≤ (m : Int))
            omega
          omega
      have h_hi : (k : Int) * (m : Int) ≤ (tDen : Int) - ((r : Int) * (D : Int) - (v : Int)) := by
        rw [htDen_cast]
        have h1 : (r : Int) * (D : Int) ≤ ((m - 1 : Nat) : Int) * (D : Int) :=
          Int.mul_le_mul_of_nonneg_right (by omega) (by omega)
        have h2 : (m : Int) * (D : Int) - ((m - 1 : Nat) : Int) * (D : Int) = (D : Int) := by
          have : ((m - 1 : Nat) : Int) = (m : Int) - 1 := by omega
          rw [this, Int.sub_mul, Int.one_mul]; omega
        have hD_def : (D : Int) = (k : Int) * (m : Int) + (c : Int) := by
          dsimp only [D]; rw [Int.natCast_add, Int.natCast_mul]
        omega
      omega
    · -- `v = k * m`: `(k * m) * tNum = (k * u) * (m * D) - k * m`
      have hkm_eq : ((k * m : Nat) : Int) * tNum = ((k * u : Nat) : Int) * (tDen : Int) + (-((k : Int) * (m : Int))) := by
        dsimp only [tNum]
        rw [Int.natCast_mul, Int.natCast_mul, htDen_cast, Int.mul_sub, Int.mul_one]
        have : (k : Int) * (m : Int) * ((u : Int) * (D : Int)) = (k : Int) * (u : Int) * ((m : Int) * (D : Int)) := by
          rw [Int.mul_assoc (k : Int), ← Int.mul_assoc (m : Int), Int.mul_comm (m : Int) (u : Int),
              Int.mul_assoc (u : Int), ← Int.mul_assoc (k : Int)]
        omega
      have h2km : 2 * iabs (-((k : Int) * (m : Int))) ≤ (tDen : Int) := by
        rw [iabs_neg, iabs_of_nonneg (Int.mul_nonneg (by omega) (by omega)), htDen_cast]
        have hD_def : (D : Int) = (k : Int) * (m : Int) + (c : Int) := by
          dsimp only [D]; rw [Int.natCast_add, Int.natCast_mul]
        have h2k_le_D : 2 * (k : Int) ≤ (D : Int) := by
          have h1 : 2 * (k : Int) ≤ (k : Int) * (m : Int) := by
            have := Int.mul_le_mul_of_nonneg_left (show (2 : Int) ≤ (m : Int) by omega) (by omega : (0 : Int) ≤ (k : Int))
            rw [Int.mul_comm] at this; exact this
          omega
        have := Int.mul_le_mul_of_nonneg_left h2k_le_D (by omega : (0 : Int) ≤ (m : Int))
        have hre : (m : Int) * (2 * (k : Int)) = 2 * ((k : Int) * (m : Int)) := by
          rw [← Int.mul_assoc, Int.mul_comm (m : Int) 2, Int.mul_assoc, Int.mul_comm (m : Int) (k : Int)]
        omega
      have hcent := iabs_sub_mul_ge_centered (by omega : (0 : Int) < (tDen : Int)) h2km ⟨((k * u : Nat) : Int), hkm_eq⟩ l
      rw [iabs_neg, iabs_of_nonneg (Int.mul_nonneg (by omega) (by omega))] at hcent
      exact hcent
  · -- Attainment `distLe (k * m)` at `l = k * u`
    refine ⟨((k * u : Nat) : Int), ?_⟩
    have hkm_eq : ((k * m : Nat) : Int) * tNum - ((k * u : Nat) : Int) * (tDen : Int) = -((k : Int) * (m : Int)) := by
      dsimp only [tNum]
      rw [Int.natCast_mul, Int.natCast_mul, htDen_cast, Int.mul_sub, Int.mul_one]
      have : (k : Int) * (m : Int) * ((u : Int) * (D : Int)) = (k : Int) * (u : Int) * ((m : Int) * (D : Int)) := by
        rw [Int.mul_assoc (k : Int), ← Int.mul_assoc (m : Int), Int.mul_comm (m : Int) (u : Int),
            Int.mul_assoc (u : Int), ← Int.mul_assoc (k : Int)]
      omega
    rw [hkm_eq, iabs_neg, iabs_of_nonneg (Int.mul_nonneg (by omega) (by omega)), htDen_cast, Int.mul_assoc]
    exact Int.le_refl _
  · -- Attainment `distLe c` at `l = (c * u) / m`
    let q0 : Nat := (c * u) / m
    have hcu_eq : (c : Int) * (u : Int) = (q0 : Int) * (m : Int) + 1 := by
      have hnat := Nat.div_add_mod (c * u) m
      rw [hcu] at hnat
      have hnat' : q0 * m + 1 = c * u := by rw [Nat.mul_comm]; exact hnat
      have hcast : ((q0 * m + 1 : Nat) : Int) = ((c * u : Nat) : Int) := by rw [hnat']
      rw [Int.natCast_add, Int.natCast_mul, Int.natCast_mul] at hcast
      exact hcast.symm
    refine ⟨(q0 : Int), ?_⟩
    have hceq : (c : Int) * tNum - (q0 : Int) * (tDen : Int) = (k : Int) * (m : Int) := by
      dsimp only [tNum]
      rw [Int.mul_sub, Int.mul_one, ← Int.mul_assoc, hcu_eq, Int.add_mul, Int.one_mul, htDen_cast, Int.mul_assoc]
      have hD_def : (D : Int) = (k : Int) * (m : Int) + (c : Int) := by
        dsimp only [D]; rw [Int.natCast_add, Int.natCast_mul]
      omega
    rw [hceq, iabs_of_nonneg (Int.mul_nonneg (by omega) (by omega)), htDen_cast, Int.mul_assoc]
    exact Int.le_refl _

/-! ### Section 5: Theorem 2 (Master `(k, d, a)` Primorial Dual-Modification Theorem) -/

/-- Membership in `V_{n,d,k,s}^{dual} = ({1, ..., n} \ {n - d, n}) ∪ {k * (n - d), s * n}`. -/
def inV2 (n d k s v : Nat) : Prop :=
  (1 ≤ v ∧ v < n ∧ v ≠ n - d) ∨ v = k * (n - d) ∨ v = s * n

/-- `1 < c1 < c2` are the two smallest integers `> 1` coprime to `m`. -/
def isFirstTwoUnits (m c1 c2 : Nat) : Prop :=
  isFirstUnit m c1 ∧ c1 < c2 ∧ Nat.gcd c2 m = 1 ∧
    ∀ v, 2 ≤ v → v < c2 → Nat.gcd v m = 1 → v = c1

/-- Theorem 2 (Lower Bound & Exact Attainment at `t* = s / (s * n + 1)`):
    Under the explicit wrap-around guard `s * n + 1 ≥ k * s * d + k + s`,
    every `v ∈ V_{n,d,k,s}^{dual}` obeys `distGe v s (s*n + 1) s (s*n + 1)`, attained at `v = 1` and `v = s*n`. -/
theorem thm2_lower {n d k s : Nat} (hd : 2 ≤ d) (hk : 2 ≤ k) (hs : 1 ≤ s) (hnd : d + 4 ≤ n)
    (hwrap : k * s * d + k + s ≤ s * n + 1) :
    (∀ v, inV2 n d k s v → distGe v s (s * n + 1) s (s * n + 1)) ∧
      distLe 1 s (s * n + 1) s (s * n + 1) ∧ distLe (s * n) s (s * n + 1) s (s * n + 1) := by
  let D : Nat := s * n + 1
  have hD_pos : 0 < D := by dsimp only [D]; omega
  refine ⟨?_, ?_, ?_⟩
  · intro v hv l
    suffices hcore : (s : Int) ≤ iabs ((v : Int) * (s : Int) - l * (D : Int)) by
      exact Int.mul_le_mul_of_nonneg_right hcore (by omega : (0 : Int) ≤ (D : Int))
    rcases hv with ⟨hv1, hvn, _⟩ | rfl | rfl
    · -- `1 ≤ v ≤ n - 1`: `s ≤ v * s ≤ (n - 1) * s = D - s - 1`
      have hvs_lo : (s : Int) ≤ (v : Int) * (s : Int) := by
        have := Int.mul_le_mul_of_nonneg_right (show (1 : Int) ≤ (v : Int) by omega) (by omega : (0 : Int) ≤ (s : Int))
        omega
      have hvs_hi : (v : Int) * (s : Int) ≤ (D : Int) - (s : Int) := by
        have hnat : v * s + s ≤ s * n := by
          have : (v + 1) * s ≤ n * s := Nat.mul_le_mul_right s (by omega)
          rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm n s] at this
          exact this
        dsimp only [D]
        have hcast : ((v * s + s : Nat) : Int) ≤ ((s * n : Nat) : Int) := Int.ofNat_le.mpr hnat
        rw [Int.natCast_add, Int.natCast_mul, Int.natCast_mul] at hcast
        omega
      have hrem := iabs_sub_mul_ge_of_rem (x := (v : Int) * (s : Int)) (by omega : (0 : Int) < (D : Int))
        (by omega : 0 ≤ (v : Int) * (s : Int)) (by omega : (v : Int) * (s : Int) < (D : Int))
        ⟨0, by simp⟩ l
      omega
    · -- `v = k * (n - d)`: `(k * (n - d)) * s = k * D - (k * s * d + k)`
      have hnat_eq : k * (n - d) * s + (k * s * d + k) = k * D := by
        dsimp only [D]
        have h1 : k * (n - d) * s + k * s * d = k * s * n := by
          have hsub : (n - d) + d = n := by omega
          calc k * (n - d) * s + k * s * d
              = k * s * (n - d) + k * s * d := by
                  rw [Nat.mul_assoc, Nat.mul_comm (n - d) s, ← Nat.mul_assoc]
            _ = k * s * ((n - d) + d) := (Nat.mul_add (k * s) (n - d) d).symm
            _ = k * s * n := by rw [hsub]
        rw [← Nat.add_assoc, h1, Nat.mul_add, Nat.mul_one, Nat.mul_assoc]
      let R : Nat := D - (k * s * d + k)
      have hrem_eq : ((k * (n - d) : Nat) : Int) * (s : Int) = ((k - 1 : Nat) : Int) * (D : Int) + (R : Int) := by
        have hnat : k * (n - d) * s = (k - 1) * D + R := by
          have hkD : k * D = (k - 1) * D + D := by
            have : k = (k - 1) + 1 := by omega
            conv => lhs; rw [this]
            rw [Nat.add_mul, Nat.one_mul]
          dsimp only [R]
          omega
        have hcast : ((k * (n - d) * s : Nat) : Int) = (((k - 1) * D + R : Nat) : Int) := by rw [hnat]
        rw [Int.natCast_mul, Int.natCast_add, Int.natCast_mul] at hcast
        exact hcast
      have hR_lo : (s : Int) ≤ (R : Int) := by dsimp only [R, D]; omega
      have hR_hi : (R : Int) ≤ (D : Int) - (s : Int) := by
        dsimp only [R, D]
        have : s ≤ k * s * d + k := by
          have h1 : 1 * s ≤ k * s := Nat.mul_le_mul_right s (by omega)
          have h2 : k * s * 1 ≤ k * s * d := Nat.mul_le_mul_left (k * s) (by omega)
          omega
        omega
      have hrem := iabs_sub_mul_ge_of_rem (by omega : (0 : Int) < (D : Int))
        (by omega : 0 ≤ (R : Int)) (by omega : (R : Int) < (D : Int))
        ⟨((k - 1 : Nat) : Int), hrem_eq⟩ l
      omega
    · -- `v = s * n`: `(s * n) * s = s * D - s`
      have hrem_eq : ((s * n : Nat) : Int) * (s : Int) = (s : Int) * (D : Int) + (-(s : Int)) := by
        dsimp only [D]
        rw [Int.natCast_add, Int.natCast_mul, Int.natCast_one, Int.mul_add, Int.mul_one]
        rw [Int.mul_assoc, Int.mul_comm (n : Int) (s : Int), ← Int.mul_assoc]
        omega
      have h2s : 2 * iabs (-(s : Int)) ≤ (D : Int) := by
        rw [iabs_neg, iabs_of_nonneg (by omega : (0 : Int) ≤ (s : Int))]
        dsimp only [D]
        have : 2 * s ≤ s * n := by
          have := Nat.mul_le_mul_left s (show 2 ≤ n by omega)
          rw [Nat.mul_comm] at this; exact this
        omega
      have hcent := iabs_sub_mul_ge_centered (by omega : (0 : Int) < (D : Int)) h2s ⟨(s : Int), hrem_eq⟩ l
      rw [iabs_neg, iabs_of_nonneg (by omega : (0 : Int) ≤ (s : Int))] at hcent
      exact hcent
  · refine ⟨0, ?_⟩
    rw [Int.natCast_one, Int.one_mul, Int.zero_mul, Int.sub_zero, iabs_of_nonneg (by omega : (0 : Int) ≤ (s : Int))]
    exact Int.le_refl _
  · refine ⟨(s : Int), ?_⟩
    have heq : ((s * n : Nat) : Int) * (s : Int) - (s : Int) * (D : Int) = -(s : Int) := by
      dsimp only [D]
      rw [Int.natCast_add, Int.natCast_mul, Int.natCast_one, Int.mul_add, Int.mul_one]
      rw [Int.mul_assoc, Int.mul_comm (n : Int) (s : Int), ← Int.mul_assoc]
      omega
    rw [heq, iabs_neg, iabs_of_nonneg (by omega : (0 : Int) ≤ (s : Int))]
    exact Int.le_refl _

/-- Theorem 2 (Upper Bound, universal for ALL valid `(n, d, k, a, c1, c2)` and EVERY rational `t`):
    No rational time `tNum / tDen` exceeds `s / (s * n + 1)` (`s = a * c1`) on all of `V_{n,d,k,s}^{dual}`. -/
theorem thm2_upper {n d k a c1 c2 : Nat}
    (hd : 2 ≤ d) (hk : 2 ≤ k) (ha : 1 ≤ a) (hnd : d + 4 ≤ n)
    (hunits : isFirstTwoUnits (n - d) c1 c2)
    (hgcd_mn : 2 ≤ Nat.gcd (n - d) n)
    (hwin1 : k * (a * d - 1) < a * c1)
    (hwin2 : k * d * (a * c1) + k ≤ c2 * (a * c1))
    (hlin2 : ((k + 1) * d - 1) * (a * c1) + k ≤ n * (a * c1))
    (hlin3 : k * d * (c1 + 1) ≤ n * c1 * (a * c1 - k * (a * d - 1)))
    {tNum : Int} {tDen : Nat} (hb : 0 < tDen) :
    ∃ v, inV2 n d k (a * c1) v ∧ distLe v tNum tDen (a * c1) (a * c1 * n + 1) := by
  let m : Nat := n - d
  let s : Nat := a * c1
  let D : Nat := s * n + 1
  have hm4 : 4 ≤ m := by dsimp only [m]; omega
  have hc1_2 : 2 ≤ c1 := hunits.1.1
  have hs2 : 2 ≤ s := by
    dsimp only [s]
    have := Nat.mul_le_mul ha hc1_2
    omega
  have hD_pos : 0 < D := by dsimp only [D]; omega
  -- `1 / (n + 1) < s / (s * n + 1)`, i.e. `D ≤ s * (n + 1)`
  have htau_ge_dir : (D : Int) ≤ (s : Int) * ((n + 1 : Nat) : Int) := by
    dsimp only [D]
    have hnat : s * n + 1 ≤ s * (n + 1) := by rw [Nat.mul_add, Nat.mul_one]; omega
    have hcast : ((s * n + 1 : Nat) : Int) ≤ ((s * (n + 1) : Nat) : Int) := Int.ofNat_le.mpr hnat
    rw [Int.natCast_mul] at hcast
    exact hcast
  apply Classical.byContradiction
  intro hno
  have hall : ∀ v, inV2 n d k s v → distGt v tNum tDen s D := by
    intro v hv
    apply Classical.byContradiction
    intro hng
    exact hno ⟨v, hv, distLe_of_not_distGt hng⟩
  rcases dirichlet_approx_rat (a := tNum) (b := tDen) (Q := n) hb (by omega) with
    ⟨q, p, hq1, hqn, hgpq, hdir⟩
  -- `q` cannot lie in `V_{n,d,k,s}^{dual}`, so `q = n` or `q = m`
  have hq_nm : q = n ∨ q = m := by
    apply Classical.byContradiction
    intro hne
    have hqin : inV2 n d k s q := Or.inl ⟨hq1, by omega, by omega⟩
    have hqgt := hall q hqin p
    have h1 := Int.mul_le_mul_of_nonneg_left htau_ge_dir (iabs_nonneg ((q : Int) * tNum - p * (tDen : Int)))
    have h2 := Int.mul_le_mul_of_nonneg_right hdir (by omega : (0 : Int) ≤ (s : Int))
    have h3 : iabs ((q : Int) * tNum - p * (tDen : Int)) * ((s : Int) * ((n + 1 : Nat) : Int)) =
        (iabs ((q : Int) * tNum - p * (tDen : Int)) * ((n + 1 : Nat) : Int)) * (s : Int) := by
      rw [Int.mul_comm (s : Int) ((n + 1 : Nat) : Int), ← Int.mul_assoc]
    rw [h3] at h1
    have h4 : (tDen : Int) * (s : Int) = (s : Int) * (tDen : Int) := Int.mul_comm _ _
    omega
  rcases hq_nm with hq_eq_n | hq_eq_m
  · -- Case 1: `q = n`
    rw [hq_eq_n] at hgpq hdir
    let δ : Int := (n : Int) * tNum - p * (tDen : Int)
    have hnt : (n : Int) * tNum = p * (tDen : Int) + δ := by dsimp only [δ]; omega
    have hδ_dir : iabs δ * ((n + 1 : Nat) : Int) ≤ (tDen : Int) := hdir
    have hδ_ne0 : δ ≠ 0 := by
      intro h0
      have hgt := hall (s * n) (Or.inr (Or.inr rfl)) ((s : Int) * p)
      have heq : ((s * n : Nat) : Int) * tNum - ((s : Int) * p) * (tDen : Int) = (s : Int) * δ := by
        rw [Int.natCast_mul, Int.mul_assoc, hnt, Int.mul_add, Int.mul_assoc]; omega
      rw [heq, h0, Int.mul_zero] at hgt
      have hz : iabs 0 = 0 := by unfold iabs; simp
      rw [hz, Int.zero_mul] at hgt
      have hpos : 0 < (s : Int) * (tDen : Int) := Int.mul_pos (by omega) (by omega)
      omega
    let sg : Int := if 0 < δ then 1 else -1
    have hsg : sg = 1 ∨ sg = -1 := by by_cases h : 0 < δ <;> simp [sg, h]
    have hsgd : 0 < sg * δ := by by_cases h : 0 < δ <;> simp [sg, h] <;> omega
    rcases exists_unit_neg_sgn (by omega : 2 ≤ n) hgpq hsg with ⟨v, hv1, hvn, hgv, K, hvp⟩
    -- Since `gcd(m, n) ≥ 2` and `gcd(v, n) = 1`, `v ≠ m`, so `v ∈ V`!
    have hvm_ne : v ≠ m := by intro heq; rw [heq] at hgv; dsimp only [m] at hgv; omega
    have hvin : inV2 n d k s v := Or.inl ⟨hv1, hvn, hvm_ne⟩
    have hsmall : (v : Int) * iabs δ < (tDen : Int) := by
      have hpos : 0 < iabs δ := by unfold iabs; split <;> omega
      have h1 : iabs δ * (v : Int) < iabs δ * ((n + 1 : Nat) : Int) := Int.mul_lt_mul_of_pos_left (by omega) hpos
      rw [Int.mul_comm] at h1
      omega
    have hub := unit_close_bound (by omega : 4 ≤ n) hsg hnt hvp hsgd hsmall (hall v hvin)
    -- `D - n * s = 1`, so `v * iabs δ * D < 1 * tDen`, hence `iabs δ * D < tDen`
    have hD_sub : (D : Int) - (n : Int) * (s : Int) = 1 := by
      dsimp only [D]; rw [Int.natCast_add, Int.natCast_mul, Int.natCast_one, Int.mul_comm]; omega
    rw [hD_sub, Int.one_mul] at hub
    have h1 : iabs δ * (D : Int) ≤ (v : Int) * iabs δ * (D : Int) := by
      have := Int.mul_le_mul_of_nonneg_right (show (1 : Int) ≤ (v : Int) by omega) (iabs_nonneg δ)
      have := Int.mul_le_mul_of_nonneg_right this (by omega : (0 : Int) ≤ (D : Int))
      rw [Int.one_mul] at this
      exact this
    -- Contradict `hall (s * n)` at `s * p`
    have hsn_gt := hall (s * n) (Or.inr (Or.inr rfl)) ((s : Int) * p)
    have heq : ((s * n : Nat) : Int) * tNum - ((s : Int) * p) * (tDen : Int) = (s : Int) * δ := by
      rw [Int.natCast_mul, Int.mul_assoc, hnt, Int.mul_add, Int.mul_assoc]; omega
    rw [heq, iabs_mul, iabs_of_nonneg (by omega : (0 : Int) ≤ (s : Int))] at hsn_gt
    have hmul := Int.mul_lt_mul_of_pos_left (show iabs δ * (D : Int) < (tDen : Int) by omega) (by omega : (0 : Int) < (s : Int))
    rw [← Int.mul_assoc] at hmul
    omega
  · -- Case 2: `q = m = n - d`
    rw [hq_eq_m] at hgpq hdir
    let δ : Int := (m : Int) * tNum - p * (tDen : Int)
    have hmt : (m : Int) * tNum = p * (tDen : Int) + δ := by dsimp only [δ]; omega
    have hδ_dir : iabs δ * ((n + 1 : Nat) : Int) ≤ (tDen : Int) := hdir
    -- From `k * m ∈ V`, obtain lower bound `s * tDen < k * iabs δ * D`
    have hkm_lb : (s : Int) * (tDen : Int) < (k : Int) * iabs δ * (D : Int) := by
      have hgt := hall (k * m) (Or.inr (Or.inl rfl)) ((k : Int) * p)
      have heq : ((k * m : Nat) : Int) * tNum - ((k : Int) * p) * (tDen : Int) = (k : Int) * δ := by
        rw [Int.natCast_mul, Int.mul_assoc, hmt, Int.mul_add, Int.mul_assoc]; omega
      rw [heq, iabs_mul, iabs_of_nonneg (by omega : (0 : Int) ≤ (k : Int))] at hgt
      exact hgt
    have hδ_ne0 : δ ≠ 0 := by
      intro h0
      rw [h0] at hkm_lb
      have hz : iabs 0 = 0 := by unfold iabs; simp
      rw [hz, Int.mul_zero, Int.zero_mul] at hkm_lb
      have hpos : 0 < (s : Int) * (tDen : Int) := Int.mul_pos (by omega) (by omega)
      omega
    let sg : Int := if 0 < δ then 1 else -1
    have hsg : sg = 1 ∨ sg = -1 := by by_cases h : 0 < δ <;> simp [sg, h]
    have hsgd : 0 < sg * δ := by by_cases h : 0 < δ <;> simp [sg, h] <;> omega
    rcases exists_unit_neg_sgn (by omega : 2 ≤ m) hgpq hsg with ⟨v, hv1, hvm, hgv, K, hvp⟩
    have hvin : inV2 n d k s v := Or.inl ⟨hv1, by dsimp only [m] at hvm; omega, by omega⟩
    have hsmall : (v : Int) * iabs δ < (tDen : Int) := by
      have hpos : 0 < iabs δ := by unfold iabs; split <;> omega
      have h1 : iabs δ * (v : Int) < iabs δ * ((n + 1 : Nat) : Int) :=
        Int.mul_lt_mul_of_pos_left (by dsimp only [m] at hvm; omega) hpos
      rw [Int.mul_comm] at h1
      omega
    have hub := unit_close_bound hm4 hsg hmt hvp hsgd hsmall (hall v hvin)
    -- `D - m * s = d * s + 1`
    have hDm : (D : Int) - (m : Int) * (s : Int) = (d : Int) * (s : Int) + 1 := by
      dsimp only [D, m]
      have hnat : s * n = (n - d) * s + d * s := by
        rw [Nat.mul_comm s n, ← Nat.add_mul]
        have : (n - d) + d = n := by omega
        rw [this]
      have hcast : ((s * n : Nat) : Int) = (((n - d) * s + d * s : Nat) : Int) := by rw [hnat]
      rw [Int.natCast_add, Int.natCast_mul, Int.natCast_mul, Int.natCast_mul] at hcast
      rw [Int.natCast_add, Int.natCast_mul, Int.natCast_one]
      omega
    rw [hDm] at hub
    -- Combine `hkm_lb` and `hub` to prove `v < c2`!
    have hv_lt_c2 : v < c2 := by
      -- `v * (s * tDen) < v * (k * iabs δ * D) = k * (v * iabs δ * D) < k * ((d * s + 1) * tDen) ≤ c2 * (s * tDen)`
      have h1 := Int.mul_lt_mul_of_pos_left hkm_lb (by omega : (0 : Int) < (v : Int))
      have h2 := Int.mul_lt_mul_of_pos_left hub (by omega : (0 : Int) < (k : Int))
      have heq_mid : (v : Int) * ((k : Int) * iabs δ * (D : Int)) =
          (k : Int) * ((v : Int) * iabs δ * (D : Int)) := by
        rw [← Int.mul_assoc, ← Int.mul_assoc, ← Int.mul_assoc, ← Int.mul_assoc, Int.mul_comm (v : Int) (k : Int)]
      rw [heq_mid] at h1
      have h3 : (k : Int) * (((d : Int) * (s : Int) + 1) * (tDen : Int)) ≤ (c2 : Int) * ((s : Int) * (tDen : Int)) := by
        have hwin2I : (k : Int) * ((d : Int) * (s : Int) + 1) ≤ (c2 : Int) * (s : Int) := by
          have hcast : ((k * d * s + k : Nat) : Int) ≤ ((c2 * s : Nat) : Int) := Int.ofNat_le.mpr hwin2
          rw [Int.natCast_add, Int.natCast_mul, Int.natCast_mul, Int.natCast_mul] at hcast
          rw [Int.mul_add, Int.mul_one, ← Int.mul_assoc]
          exact hcast
        have hm := Int.mul_le_mul_of_nonneg_right hwin2I (by omega : (0 : Int) ≤ (tDen : Int))
        rw [Int.mul_assoc, Int.mul_assoc] at hm
        exact hm
      have hlt_prod : (v : Int) * ((s : Int) * (tDen : Int)) < (c2 : Int) * ((s : Int) * (tDen : Int)) := by omega
      have hst_pos : 0 < (s : Int) * (tDen : Int) := Int.mul_pos (by omega) (by omega)
      have hv_ltI : (v : Int) < (c2 : Int) := Int.lt_of_mul_lt_mul_right hlt_prod (by omega)
      omega
    -- Therefore `v = 1` or `v = c1`!
    have hv_cases : v = 1 ∨ v = c1 := by
      by_cases hv1' : v = 1
      · exact Or.inl hv1'
      · exact Or.inr (hunits.2.2.2 v (by omega) hv_lt_c2 hgv)
    rcases hv_cases with hv_eq_1 | hv_eq_c1
    · -- Subcase 2a (`v = 1`): speed `m + 1 ∈ V` gives contradiction via `hlin2`
      rw [hv_eq_1] at hvp
      have hp1 : p = K * (m : Int) - sg := by rw [Int.natCast_one, Int.one_mul] at hvp; exact hvp
      have hm1_in : inV2 n d k s (m + 1) := Or.inl ⟨by omega, by dsimp only [m]; omega, by omega⟩
      have hsmall1 : ((m + 1 : Nat) : Int) * iabs δ < (tDen : Int) := by
        have hpos : 0 < iabs δ := by unfold iabs; split <;> omega
        have h1 : iabs δ * ((m + 1 : Nat) : Int) < iabs δ * ((n + 1 : Nat) : Int) :=
          Int.mul_lt_mul_of_pos_left (by dsimp only [m]; omega) hpos
        rw [Int.mul_comm] at h1
        omega
      have hshift := unit_one_shift_bound hm4 hsg hmt hp1 hsgd hsmall1 (hall (m + 1) hm1_in)
      rw [hDm] at hshift
      -- Multiply `hkm_lb` by `m + 1` and `hshift` by `k` -> `(m + 1) * s < k * (d * s + 1)`, contradicting `hlin2`!
      have h1 := Int.mul_lt_mul_of_pos_left hkm_lb (by omega : (0 : Int) < ((m + 1 : Nat) : Int))
      have h2 := Int.mul_lt_mul_of_pos_left hshift (by omega : (0 : Int) < (k : Int))
      have heq_mid : ((m + 1 : Nat) : Int) * ((k : Int) * iabs δ * (D : Int)) =
          (k : Int) * (((m + 1 : Nat) : Int) * iabs δ * (D : Int)) := by
        rw [← Int.mul_assoc, ← Int.mul_assoc, ← Int.mul_assoc, ← Int.mul_assoc, Int.mul_comm ((m + 1 : Nat) : Int) (k : Int)]
      rw [heq_mid] at h1
      have hlt_t : ((m + 1 : Nat) : Int) * ((s : Int) * (tDen : Int)) <
          (k : Int) * (((d : Int) * (s : Int) + 1) * (tDen : Int)) := by omega
      rw [← Int.mul_assoc, ← Int.mul_assoc] at hlt_t
      have hlt_ms : ((m + 1 : Nat) : Int) * (s : Int) < (k : Int) * ((d : Int) * (s : Int) + 1) :=
        Int.lt_of_mul_lt_mul_right hlt_t (by omega)
      -- Contradicts `hlin2 : ((k + 1) * d - 1) * s + k ≤ n * s`
      have hcontra : (k : Int) * ((d : Int) * (s : Int) + 1) ≤ ((m + 1 : Nat) : Int) * (s : Int) := by
        have hnat : k * d * s + k ≤ (m + 1) * s := by
          have hlin2' : ((k + 1) * d - 1) * s + k ≤ n * s := hlin2
          have h1' : ((k + 1) * d - 1) * s = k * d * s + (d - 1) * s := by
            have : (k + 1) * d - 1 = k * d + (d - 1) := by rw [Nat.add_mul, Nat.one_mul]; omega
            rw [this, Nat.add_mul]
          have h2' : (m + 1) * s + (d - 1) * s = n * s := by
            rw [← Nat.add_mul]
            have : (m + 1) + (d - 1) = n := by dsimp only [m]; omega
            rw [this]
          omega
        have hcast : ((k * d * s + k : Nat) : Int) ≤ (((m + 1) * s : Nat) : Int) := Int.ofNat_le.mpr hnat
        rw [Int.natCast_add, Int.natCast_mul, Int.natCast_mul] at hcast
        rw [Int.mul_add, Int.mul_one, ← Int.mul_assoc]
        exact hcast
      omega
    · -- Subcase 2b (`v = c1`): speed `s * n = a * c1 * (m + d)` satisfies `distLe (s * n)` at `a * (n * K - sg)`!
      rw [hv_eq_c1] at hvp hub
      let L : Int := (a : Int) * ((n : Int) * K - sg)
      have hsn_gt := hall (s * n) (Or.inr (Or.inr rfl)) L
      -- Identity: `m * ((s * n) * tNum - L * tDen) = sg * (s * n * iabs δ - (a * d) * tDen)`
      have hident : (m : Int) * (((s * n : Nat) : Int) * tNum - L * (tDen : Int)) =
          (s : Int) * (n : Int) * δ - sg * ((a : Int) * (d : Int) * (tDen : Int)) := by
        have hn_eq : (n : Int) = (m : Int) + (d : Int) := by dsimp only [m]; omega
        have hs_eq : (s : Int) = (a : Int) * (c1 : Int) := Int.natCast_mul a c1
        -- `m * (s * n * tNum) = s * n * (p * tDen + δ) = a * n * (c1 * p) * tDen + s * n * δ`
        -- `= a * n * (K * m - sg) * tDen + s * n * δ`
        have hpart1 : (m : Int) * (((s * n : Nat) : Int) * tNum) =
            (a : Int) * (n : Int) * (K * (m : Int) - sg) * (tDen : Int) + (s : Int) * (n : Int) * δ := by
          rw [Int.natCast_mul, ← Int.mul_assoc, Int.mul_comm (m : Int) ((s : Int) * (n : Int)),
              Int.mul_assoc, hmt, Int.mul_add]
          have hsub1 : (s : Int) * (n : Int) * (p * (tDen : Int)) =
              (a : Int) * (n : Int) * ((c1 : Int) * p) * (tDen : Int) := by
            rw [hs_eq]
            -- rearrange `(a * c1) * n * (p * tDen) = a * n * (c1 * p) * tDen`
            rw [Int.mul_assoc (a : Int) (c1 : Int) (n : Int), Int.mul_comm (c1 : Int) (n : Int),
                ← Int.mul_assoc (a : Int) (n : Int) (c1 : Int),
                ← Int.mul_assoc ((a : Int) * (n : Int) * (c1 : Int)) p (tDen : Int),
                Int.mul_assoc ((a : Int) * (n : Int)) (c1 : Int) p]
          rw [hsub1, hvp]
        -- `m * (L * tDen) = a * (n * K * m - sg * m) * tDen`
        have hpart2 : (m : Int) * (L * (tDen : Int)) =
            (a : Int) * ((n : Int) * (K * (m : Int)) - sg * (m : Int)) * (tDen : Int) := by
          dsimp only [L]
          rw [← Int.mul_assoc, Int.mul_comm (m : Int), Int.mul_assoc (a : Int),
              Int.sub_mul, Int.mul_assoc (n : Int) K (m : Int)]
        rw [Int.mul_sub, hpart1, hpart2]
        -- Subtracting `(a * n * (K*m - sg) - a * (n*K*m - sg*m)) * tDen = -a * sg * (n - m) * tDen = -sg * a * d * tDen`!
        have hdiff_coeff : (a : Int) * (n : Int) * (K * (m : Int) - sg) -
            (a : Int) * ((n : Int) * (K * (m : Int)) - sg * (m : Int)) =
            -(sg * ((a : Int) * (d : Int))) := by
          rw [Int.mul_sub, Int.mul_sub, Int.mul_assoc (a : Int) (n : Int) (K * (m : Int))]
          have h1 : (a : Int) * (n : Int) * sg - (a : Int) * (sg * (m : Int)) =
              sg * ((a : Int) * (d : Int)) := by
            rw [hn_eq, Int.mul_add, Int.add_mul]
            have t1 : (a : Int) * (m : Int) * sg = (a : Int) * (sg * (m : Int)) := by ac_rfl
            have t2 : (a : Int) * (d : Int) * sg = sg * ((a : Int) * (d : Int)) := by ac_rfl
            omega
          omega
        have h3 : (a : Int) * (n : Int) * (K * (m : Int) - sg) * (tDen : Int) -
            (a : Int) * ((n : Int) * (K * (m : Int)) - sg * (m : Int)) * (tDen : Int) =
            -(sg * ((a : Int) * (d : Int) * (tDen : Int))) := by
          rw [← Int.sub_mul, hdiff_coeff, Int.neg_mul, Int.mul_assoc sg]
        omega
      -- Write `X := (a * d) * tDen - s * n * iabs δ`; show `iabs (s*n*δ - sg*(a*d*tDen)) = iabs X`
      let X : Int := (a : Int) * (d : Int) * (tDen : Int) - (s : Int) * (n : Int) * iabs δ
      have habs_X : iabs ((s : Int) * (n : Int) * δ - sg * ((a : Int) * (d : Int) * (tDen : Int))) = iabs X := by
        dsimp only [X]
        rcases hsg with h1 | h1
        · rw [h1] at hsgd ⊢
          have hdpos : 0 < δ := by omega
          rw [iabs_of_nonneg (by omega : 0 ≤ δ), Int.one_mul, ← iabs_neg]
          congr 1; omega
        · rw [h1] at hsgd ⊢
          have hdneg : δ < 0 := by omega
          rw [iabs_of_neg hdneg, Int.mul_neg, Int.neg_mul, Int.one_mul]
          congr 1; omega
      -- Multiply `hsn_gt` by `m > 0` to get `m * s * tDen < iabs X * D`
      have hsn_m := Int.mul_lt_mul_of_pos_left hsn_gt (by omega : (0 : Int) < (m : Int))
      have hsn_m' : (m : Int) * (s : Int) * (tDen : Int) < iabs X * (D : Int) := by
        have hl : (m : Int) * ((s : Int) * (tDen : Int)) = (m : Int) * (s : Int) * (tDen : Int) := by rw [Int.mul_assoc]
        have hr : (m : Int) * (iabs (((s * n : Nat) : Int) * tNum - L * (tDen : Int)) * (D : Int)) =
            iabs ((m : Int) * (((s * n : Nat) : Int) * tNum - L * (tDen : Int))) * (D : Int) := by
          rw [← Int.mul_assoc, iabs_mul, iabs_of_nonneg (by omega : (0 : Int) ≤ (m : Int))]
        rw [hl, hr, hident, habs_X] at hsn_m
        exact hsn_m
      -- Show BOTH `-m * s * tDen < X * D` AND `X * D ≤ m * s * tDen`, giving `iabs X * D ≤ m * s * tDen`, contradiction!
      have hX_lo : -((m : Int) * (s : Int) * (tDen : Int)) < X * (D : Int) := by
        -- From `hub`: `c1 * iabs δ * D < (d * s + 1) * tDen`; multiply by `a * n > 0`:
        -- `s * n * iabs δ * D < a * n * (d * s + 1) * tDen`
        have han_pos : (0 : Int) < (a : Int) * (n : Int) := Int.mul_pos (by omega) (by omega)
        have hmul := Int.mul_lt_mul_of_pos_left hub han_pos
        have hlhs : (a : Int) * (n : Int) * ((c1 : Int) * iabs δ * (D : Int)) =
            (s : Int) * (n : Int) * iabs δ * (D : Int) := by
          have hs_eq : (s : Int) = (a : Int) * (c1 : Int) := Int.natCast_mul a c1
          rw [hs_eq]
          rw [← Int.mul_assoc ((a : Int) * (n : Int)), ← Int.mul_assoc ((a : Int) * (n : Int)),
              Int.mul_assoc (a : Int) (n : Int) (c1 : Int), Int.mul_comm (n : Int) (c1 : Int),
              ← Int.mul_assoc (a : Int) (c1 : Int) (n : Int)]
        rw [hlhs] at hmul
        -- Compute `X * D = (a * d * D) * tDen - s * n * iabs δ * D`
        -- `a * d * D - a * n * (d * s + 1) = a * (d * (s * n + 1) - n * d * s - n) = a * (d - n) = -a * m`!
        have hident_lo : (a : Int) * (d : Int) * (D : Int) - (a : Int) * (n : Int) * ((d : Int) * (s : Int) + 1) =
            -((a : Int) * (m : Int)) := by
          have hD_def : (D : Int) = (s : Int) * (n : Int) + 1 := by
            dsimp only [D]; rw [Int.natCast_add, Int.natCast_mul, Int.natCast_one]
          have hm_def : (m : Int) = (n : Int) - (d : Int) := by dsimp only [m]; omega
          rw [hD_def, Int.mul_add, Int.mul_one, Int.mul_add, Int.mul_one, hm_def, Int.mul_sub]
          have h1 : (a : Int) * (d : Int) * ((s : Int) * (n : Int)) = (a : Int) * (n : Int) * ((d : Int) * (s : Int)) := by
            ac_rfl
          omega
        have hX_exp : X * (D : Int) = (a : Int) * (d : Int) * (D : Int) * (tDen : Int) -
            (s : Int) * (n : Int) * iabs δ * (D : Int) := by
          dsimp only [X]
          rw [Int.sub_mul, Int.mul_assoc ((a : Int) * (d : Int)) (tDen : Int) (D : Int),
              Int.mul_comm (tDen : Int) (D : Int), ← Int.mul_assoc ((a : Int) * (d : Int)) (D : Int) (tDen : Int)]
        have hlt_am : -((a : Int) * (m : Int)) * (tDen : Int) < X * (D : Int) := by
          rw [hX_exp, ← hident_lo, Int.sub_mul, Int.mul_assoc ((a : Int) * (n : Int))]
          omega
        have ham_le_ms : (a : Int) * (m : Int) ≤ (m : Int) * (s : Int) := by
          have hnat : a * m ≤ m * s := by
            dsimp only [s]
            have h1 : a * m ≤ a * (m * c1) := by
              have := Nat.mul_le_mul_left a (Nat.mul_le_mul_left m (show 1 ≤ c1 by omega))
              rw [Nat.mul_one] at this
              exact this
            have h2 : a * (m * c1) = m * (a * c1) := by ac_rfl
            omega
          have hcast : ((a * m : Nat) : Int) ≤ ((m * s : Nat) : Int) := Int.ofNat_le.mpr hnat
          rw [Int.natCast_mul, Int.natCast_mul] at hcast
          exact hcast
        have hmul_t := Int.mul_le_mul_of_nonneg_right ham_le_ms (by omega : (0 : Int) ≤ (tDen : Int))
        rw [Int.neg_mul] at hlt_am
        omega
      have hX_hi : X * (D : Int) ≤ (m : Int) * (s : Int) * (tDen : Int) := by
        -- Multiply by `k > 0`: `k * (X * D) = k * a * d * D * tDen - s * n * (k * iabs δ * D)`
        -- `< (k * a * d * D - s * s * n) * tDen ≤ k * m * s * tDen` (by `hlin3`)!
        have hsn_pos : (0 : Int) < (s : Int) * (n : Int) := Int.mul_pos (by omega) (by omega)
        have hkm_sn := Int.mul_lt_mul_of_pos_left hkm_lb hsn_pos
        have hkX : (k : Int) * (X * (D : Int)) =
            (k : Int) * (a : Int) * (d : Int) * (D : Int) * (tDen : Int) -
            (s : Int) * (n : Int) * ((k : Int) * iabs δ * (D : Int)) := by
          dsimp only [X]
          rw [Int.sub_mul, Int.mul_sub]
          have h1 : (k : Int) * ((a : Int) * (d : Int) * (tDen : Int) * (D : Int)) =
              (k : Int) * (a : Int) * (d : Int) * (D : Int) * (tDen : Int) := by
            rw [Int.mul_assoc ((a : Int) * (d : Int)) (tDen : Int) (D : Int), Int.mul_comm (tDen : Int) (D : Int),
                ← Int.mul_assoc ((a : Int) * (d : Int)) (D : Int) (tDen : Int),
                ← Int.mul_assoc (k : Int), ← Int.mul_assoc (k : Int), ← Int.mul_assoc (k : Int)]
          have h2 : (k : Int) * ((s : Int) * (n : Int) * iabs δ * (D : Int)) =
              (s : Int) * (n : Int) * ((k : Int) * iabs δ * (D : Int)) := by
            rw [← Int.mul_assoc (k : Int), ← Int.mul_assoc (k : Int),
                Int.mul_comm (k : Int) ((s : Int) * (n : Int)),
                Int.mul_assoc ((s : Int) * (n : Int)) (k : Int) (iabs δ),
                Int.mul_assoc ((s : Int) * (n : Int)) ((k : Int) * iabs δ) (D : Int)]
          rw [h1, h2]
        have hlin3_scaled : (k : Int) * (a : Int) * (d : Int) * (D : Int) - (s : Int) * (n : Int) * (s : Int) ≤
            (k : Int) * (m : Int) * (s : Int) := by
          -- Algebraically: `k*a*d*(s*n + 1) - s^2*n ≤ k*(n - d)*s`
          -- `⇔ (s - k*(a*d - 1))*s*n ≥ k*d*(a*s + a)` — wait: divide by `a`!
          -- `k*a*d*(s*n + 1) - s^2*n - k*(n-d)*s = a * (k*d*(c1 + 1) - n*c1*(a*c1 - k*(a*d - 1)))`!
          have hD_def : (D : Int) = (s : Int) * (n : Int) + 1 := by
            dsimp only [D]; rw [Int.natCast_add, Int.natCast_mul, Int.natCast_one]
          have hm_def : (m : Int) = (n : Int) - (d : Int) := by dsimp only [m]; omega
          have hs_def : (s : Int) = (a : Int) * (c1 : Int) := Int.natCast_mul a c1
          have hlin3I : (k : Int) * (d : Int) * ((c1 : Int) + 1) ≤
              (n : Int) * (c1 : Int) * ((a : Int) * (c1 : Int) - (k : Int) * ((a : Int) * (d : Int) - 1)) := by
            have hcast : ((k * d * (c1 + 1) : Nat) : Int) ≤ ((n * c1 * (a * c1 - k * (a * d - 1)) : Nat) : Int) :=
              Int.ofNat_le.mpr hlin3
            have hsub_pos : k * (a * d - 1) ≤ a * c1 := by omega
            have had1 : 1 ≤ a * d := by
              have := Nat.mul_le_mul ha (show 1 ≤ d by omega); omega
            rw [Int.natCast_mul, Int.natCast_mul, Int.natCast_add, Int.natCast_one,
                Int.natCast_mul, Int.natCast_mul, Int.natCast_sub hsub_pos,
                Int.natCast_mul, Int.natCast_mul, Int.natCast_sub had1,
                Int.natCast_mul, Int.natCast_one] at hcast
            exact hcast
          have hmul_a := Int.mul_le_mul_of_nonneg_left hlin3I (by omega : (0 : Int) ≤ (a : Int))
          -- Expand both sides and compare with target
          have hdiff_eq :
              (k : Int) * (a : Int) * (d : Int) * (D : Int) - (s : Int) * (n : Int) * (s : Int) -
                (k : Int) * (m : Int) * (s : Int) =
              (a : Int) * ((k : Int) * (d : Int) * ((c1 : Int) + 1)) -
              (a : Int) * ((n : Int) * (c1 : Int) * ((a : Int) * (c1 : Int) - (k : Int) * ((a : Int) * (d : Int) - 1))) := by
            rw [hD_def, hm_def, hs_def]
            -- Pure polynomial identity in `Int` (expand via distributivity + associativity)
            have e1 : (k : Int) * (a : Int) * (d : Int) * ((a : Int) * (c1 : Int) * (n : Int) + 1) =
                (k : Int) * (a : Int) * (d : Int) * ((a : Int) * (c1 : Int) * (n : Int)) +
                (k : Int) * (a : Int) * (d : Int) := by rw [Int.mul_add, Int.mul_one]
            have e2 : (k : Int) * ((n : Int) - (d : Int)) * ((a : Int) * (c1 : Int)) =
                (k : Int) * (n : Int) * ((a : Int) * (c1 : Int)) - (k : Int) * (d : Int) * ((a : Int) * (c1 : Int)) := by
              rw [Int.mul_sub, Int.sub_mul]
            have e3 : (a : Int) * ((k : Int) * (d : Int) * ((c1 : Int) + 1)) =
                (k : Int) * (d : Int) * ((a : Int) * (c1 : Int)) + (k : Int) * (a : Int) * (d : Int) := by
              rw [Int.mul_add, Int.mul_one, Int.mul_add]
              have p1 : (a : Int) * ((k : Int) * (d : Int) * (c1 : Int)) = (k : Int) * (d : Int) * ((a : Int) * (c1 : Int)) := by
                rw [← Int.mul_assoc, Int.mul_comm (a : Int) ((k : Int) * (d : Int)), Int.mul_assoc]
              have p2 : (a : Int) * ((k : Int) * (d : Int)) = (k : Int) * (a : Int) * (d : Int) := by
                rw [← Int.mul_assoc, Int.mul_comm (a : Int) (k : Int)]
              rw [p1, p2]
            have e4 : (a : Int) * ((n : Int) * (c1 : Int) * ((a : Int) * (c1 : Int) - (k : Int) * ((a : Int) * (d : Int) - 1))) =
                (a : Int) * (c1 : Int) * (n : Int) * ((a : Int) * (c1 : Int)) -
                (k : Int) * (a : Int) * (d : Int) * ((a : Int) * (c1 : Int) * (n : Int)) +
                (k : Int) * (n : Int) * ((a : Int) * (c1 : Int)) := by
              have hinner : (k : Int) * ((a : Int) * (d : Int) - 1) = (k : Int) * ((a : Int) * (d : Int)) - (k : Int) := by
                rw [Int.mul_sub, Int.mul_one]
              rw [hinner, Int.mul_sub, Int.mul_sub, Int.mul_sub, Int.mul_sub]
              have q1 : (a : Int) * ((n : Int) * (c1 : Int) * ((a : Int) * (c1 : Int))) =
                  (a : Int) * (c1 : Int) * (n : Int) * ((a : Int) * (c1 : Int)) := by ac_rfl
              have q2 : (a : Int) * ((n : Int) * (c1 : Int) * ((k : Int) * ((a : Int) * (d : Int)))) =
                  (k : Int) * (a : Int) * (d : Int) * ((a : Int) * (c1 : Int) * (n : Int)) := by ac_rfl
              have q3 : (a : Int) * ((n : Int) * (c1 : Int) * (k : Int)) =
                  (k : Int) * (n : Int) * ((a : Int) * (c1 : Int)) := by ac_rfl
              omega
            rw [e1, e2, e3, e4]
            omega
          omega
        have hmul_t := Int.mul_le_mul_of_nonneg_right hlin3_scaled (by omega : (0 : Int) ≤ (tDen : Int))
        rw [Int.sub_mul, Int.mul_assoc ((s : Int) * (n : Int)) (s : Int) (tDen : Int)] at hmul_t
        have hkX_lt : (k : Int) * (X * (D : Int)) < (k : Int) * ((m : Int) * (s : Int) * (tDen : Int)) := by
          rw [hkX, ← Int.mul_assoc (k : Int) ((m : Int) * (s : Int)) (tDen : Int),
              ← Int.mul_assoc (k : Int) (m : Int) (s : Int)]
          omega
        have hle := Int.le_of_lt (Int.lt_of_mul_lt_mul_left hkX_lt (by omega : (0 : Int) ≤ (k : Int)))
        exact hle
      -- Now `iabs (X * D) = iabs X * D ≤ m * s * tDen`, contradicting `hsn_m'`!
      have hX_abs : iabs X * (D : Int) ≤ (m : Int) * (s : Int) * (tDen : Int) := by
        have h1 : iabs X * (D : Int) = iabs (X * (D : Int)) := by
          rw [iabs_mul, iabs_of_nonneg (by omega : (0 : Int) ≤ (D : Int))]
        rw [h1]
        unfold iabs
        split <;> omega
      omega

/-- Exact kernel identification of `E_8 #1 = [1, 2, 3, 4, 5, 7, 18, 40]` (`ML = 5/41`) via Theorem 2. -/
theorem thm2_e8_sporadic_1 :
    (∀ v, inV2 8 2 3 5 v → distGe v 5 41 5 41) ∧
    (∀ (tNum : Int) (tDen : Nat), 0 < tDen → ∃ v, inV2 8 2 3 5 v ∧ distLe v tNum tDen 5 41) := by
  have hunits : isFirstTwoUnits 6 5 7 := by
    refine ⟨⟨by omega, by decide, ?_⟩, by omega, by decide, ?_⟩
    · intro v hv1 hv2
      have : v = 2 ∨ v = 3 ∨ v = 4 := by omega
      rcases this with rfl | rfl | rfl <;> decide
    · intro v hv1 hv2 hgv
      have : v = 2 ∨ v = 3 ∨ v = 4 ∨ v = 5 ∨ v = 6 := by omega
      rcases this with rfl | rfl | rfl | rfl | rfl
      · exact absurd hgv (by decide)
      · exact absurd hgv (by decide)
      · exact absurd hgv (by decide)
      · rfl
      · exact absurd hgv (by decide)
  refine ⟨(thm2_lower (n := 8) (d := 2) (k := 3) (s := 5) (by omega) (by omega) (by omega) (by omega) (by omega)).1, ?_⟩
  intro tNum tDen hb
  exact thm2_upper (n := 8) (d := 2) (k := 3) (a := 1) (c1 := 5) (c2 := 7)
    (by omega) (by omega) (by omega) (by omega) hunits (by decide)
    (by omega) (by omega) (by omega) (by omega) hb

/-- Exact kernel identification of `E_8 #2 = [1, 2, 3, 4, 5, 7, 18, 80]` (`ML = 10/81`) via Theorem 2. -/
theorem thm2_e8_sporadic_2 :
    (∀ v, inV2 8 2 3 10 v → distGe v 10 81 10 81) ∧
    (∀ (tNum : Int) (tDen : Nat), 0 < tDen → ∃ v, inV2 8 2 3 10 v ∧ distLe v tNum tDen 10 81) := by
  have hunits : isFirstTwoUnits 6 5 7 := by
    refine ⟨⟨by omega, by decide, ?_⟩, by omega, by decide, ?_⟩
    · intro v hv1 hv2
      have : v = 2 ∨ v = 3 ∨ v = 4 := by omega
      rcases this with rfl | rfl | rfl <;> decide
    · intro v hv1 hv2 hgv
      have : v = 2 ∨ v = 3 ∨ v = 4 ∨ v = 5 ∨ v = 6 := by omega
      rcases this with rfl | rfl | rfl | rfl | rfl
      · exact absurd hgv (by decide)
      · exact absurd hgv (by decide)
      · exact absurd hgv (by decide)
      · rfl
      · exact absurd hgv (by decide)
  refine ⟨(thm2_lower (n := 8) (d := 2) (k := 3) (s := 10) (by omega) (by omega) (by omega) (by omega) (by omega)).1, ?_⟩
  intro tNum tDen hb
  exact thm2_upper (n := 8) (d := 2) (k := 3) (a := 2) (c1 := 5) (c2 := 7)
    (by omega) (by omega) (by omega) (by omega) hunits (by decide)
    (by omega) (by omega) (by omega) (by omega) hb

/-- Concrete Kernel Sharpness Witness (`a = a_max + 1 = 3` failure for the `E_8 #1/#2` family):
    For `(n, d, k, c1) = (8, 2, 3, 5)`, `thm2_e8_sporadic_1` (`a = 1, s = 5`) and `thm2_e8_sporadic_2`
    (`a = 2, s = 10`) hold exactly, whereas at `a = 3` (`s = 15`), every `v ∈ inV2 8 2 3 15`
    strictly exceeds `15 / 121` at `t = 4 / 23` (attaining `3 / 23 > 15 / 121`). -/
theorem thm2_sharp_a_max_failure_e8 :
    ∀ v, inV2 8 2 3 15 v → distGt v 4 23 15 121 := by
  intro v hv l
  have hv_cases : v = 1 ∨ v = 2 ∨ v = 3 ∨ v = 4 ∨ v = 5 ∨ v = 7 ∨ v = 18 ∨ v = 120 := by
    rcases hv with ⟨h1, h2, h3⟩ | rfl | rfl <;> omega
  have hge3 : ∀ x : Nat, 3 ≤ (x * 4) % 23 → (x * 4) % 23 ≤ 20 →
      (15 : Int) * 23 < iabs ((x : Int) * 4 - l * 23) * 121 := by
    intro x hlo hhi
    have hrem_eq : (x : Int) * 4 = (((x * 4) / 23 : Nat) : Int) * 23 + (((x * 4) % 23 : Nat) : Int) := by
      have hnat : x * 4 = (x * 4) / 23 * 23 + (x * 4) % 23 := by
        have := Nat.div_add_mod (x * 4) 23; rw [Nat.mul_comm] at this; omega
      have hcast : ((x * 4 : Nat) : Int) = ((((x * 4) / 23) * 23 + (x * 4) % 23 : Nat) : Int) := by rw [← hnat]
      rw [Int.natCast_mul, Int.natCast_add, Int.natCast_mul] at hcast
      exact hcast
    have hrem := iabs_sub_mul_ge_of_rem (x := (x : Int) * 4) (by omega : (0 : Int) < 23)
      (by omega : 0 ≤ (((x * 4) % 23 : Nat) : Int)) (by omega : (((x * 4) % 23 : Nat) : Int) < 23)
      ⟨(((x * 4) / 23 : Nat) : Int), hrem_eq⟩ l
    omega
  rcases hv_cases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    exact hge3 _ (by decide) (by decide)

/-- Universal Even-`n` Corollary of Theorem 2:
    For EVERY even `n ≥ 6` and the first two units `c1 < c2` modulo `n - 2`,
    `V_{n,2,2,c1}^{dual}` has exact maximum loneliness `c1 / (c1 * n + 1) < 1 / n`. -/
theorem thm2_even_n_universal {n c1 c2 : Nat} (hn : 6 ≤ n) (heven : n % 2 = 0)
    (hunits : isFirstTwoUnits (n - 2) c1 c2) :
    (∀ v, inV2 n 2 2 c1 v → distGe v c1 (c1 * n + 1) c1 (c1 * n + 1)) ∧
    (∀ (tNum : Int) (tDen : Nat), 0 < tDen → ∃ v, inV2 n 2 2 c1 v ∧ distLe v tNum tDen c1 (c1 * n + 1)) := by
  have hm_even : (n - 2) % 2 = 0 := by omega
  have h2_div_m : 2 ∣ (n - 2) := Nat.dvd_of_mod_eq_zero hm_even
  have h2_div_n : 2 ∣ n := Nat.dvd_of_mod_eq_zero heven
  have hgcd_mn : 2 ≤ Nat.gcd (n - 2) n :=
    Nat.le_of_dvd (Nat.gcd_pos_of_pos_right _ (by omega)) (Nat.dvd_gcd h2_div_m h2_div_n)
  have hc1_ne2 : c1 ≠ 2 := by
    intro h2
    have hg := hunits.1.2.1
    rw [h2] at hg
    have : 2 ∣ Nat.gcd 2 (n - 2) := Nat.dvd_gcd (Nat.dvd_refl 2) h2_div_m
    have : 2 ≤ Nat.gcd 2 (n - 2) := Nat.le_of_dvd (by omega) this
    omega
  have hc1_ge3 : 3 ≤ c1 := by have := hunits.1.1; omega
  have hc2_ne4 : c2 ≠ 4 := by
    intro h4
    have hg := hunits.2.2.1
    rw [h4] at hg
    have : 2 ∣ Nat.gcd 4 (n - 2) := Nat.dvd_gcd (by decide) h2_div_m
    have : 2 ≤ Nat.gcd 4 (n - 2) := Nat.le_of_dvd (by omega) this
    omega
  have hc2_ge5 : 5 ≤ c2 := by have := hunits.2.1; omega
  have hwrap : 2 * c1 * 2 + 2 + c1 ≤ c1 * n + 1 := by
    have h6 : 6 * c1 ≤ n * c1 := Nat.mul_le_mul_right c1 hn
    rw [Nat.mul_comm n c1] at h6
    omega
  have hwin2 : 2 * 2 * (1 * c1) + 2 ≤ c2 * (1 * c1) := by
    rw [Nat.one_mul]
    have h5 : 5 * c1 ≤ c2 * c1 := Nat.mul_le_mul_right c1 hc2_ge5
    omega
  have hlin2 : ((2 + 1) * 2 - 1) * (1 * c1) + 2 ≤ n * (1 * c1) := by
    rw [Nat.one_mul]
    have h6 : 6 * c1 ≤ n * c1 := Nat.mul_le_mul_right c1 hn
    omega
  have hlin3 : 2 * 2 * (c1 + 1) ≤ n * c1 * (1 * c1 - 2 * (1 * 2 - 1)) := by
    have hsimp : 1 * c1 - 2 * (1 * 2 - 1) = c1 - 2 := by omega
    rw [hsimp]
    have hsub : 1 ≤ c1 - 2 := by omega
    have h6 : 6 * c1 ≤ n * c1 := Nat.mul_le_mul_right c1 hn
    have hmul : n * c1 * 1 ≤ n * c1 * (c1 - 2) := Nat.mul_le_mul_left (n * c1) hsub
    rw [Nat.mul_one] at hmul
    omega
  refine ⟨(thm2_lower (n := n) (d := 2) (k := 2) (s := c1) (by omega) (by omega) (by omega) (by omega) hwrap).1, ?_⟩
  intro tNum tDen hb
  have hup := thm2_upper (n := n) (d := 2) (k := 2) (a := 1) (c1 := c1) (c2 := c2) (tNum := tNum)
    (by omega) (by omega) (by omega) (by omega) hunits hgcd_mn (by omega) hwin2 hlin2 hlin3 hb
  simp only [Nat.one_mul] at hup
  exact hup

/-! ## Section 6: Theorem 3 (Unconditional Resolution of Zhang Question 5.1) -/

theorem le_iabs (x : Int) : x ≤ iabs x := by unfold iabs; split <;> omega
theorem neg_le_iabs (x : Int) : -x ≤ iabs x := by unfold iabs; split <;> omega
theorem cast2 : ((2 : Nat) : Int) = 2 := rfl
theorem cast4 : ((4 : Nat) : Int) = 4 := rfl

/-- Membership in the single-speed modification `V = ({1, ..., n} \ {r}) ∪ {w}`. -/
def inV3 (n r w v : Nat) : Prop :=
  (1 ≤ v ∧ v ≤ n ∧ v ≠ r) ∨ v = w

/-- Symmetry of torus distance under `t ↦ 1 - t`: `distGe v (tDen - tNum) tDen a b ↔ distGe v tNum tDen a b`. -/
theorem distGe_one_sub {v a b tDen : Nat} {tNum : Int}
    (h : distGe v ((tDen : Int) - tNum) tDen a b) : distGe v tNum tDen a b := by
  intro l
  have hl := h ((v : Int) - l)
  have heq : (v : Int) * ((tDen : Int) - tNum) - ((v : Int) - l) * (tDen : Int) =
      -(((v : Int) * tNum - l * (tDen : Int))) := by
    rw [Int.mul_sub, Int.sub_mul]; omega
  rw [heq, iabs_neg] at hl
  exact hl

/-- Zero-real rational endpoint lemma: if `[L / D, R / D]` has width `≥ 2 / (n * w)` (i.e., `2 * D ≤ (R - L) * n * w`),
    then it contains a rational point `tNum / tDen` at which speed `w` has torus distance `≥ 1 / n`. -/
theorem uncovered_rational_in_interval {n w D : Nat} {L R : Int}
    (hn : 2 ≤ n) (hw : 1 ≤ w) (hD : 0 < D) (hLR : L ≤ R)
    (hwide : 2 * (D : Int) ≤ (R - L) * ((n * w : Nat) : Int)) :
    ∃ (tNum : Int) (tDen : Nat), 0 < tDen ∧
      L * (tDen : Int) ≤ tNum * (D : Int) ∧
      tNum * (D : Int) ≤ R * (tDen : Int) ∧
      distGe w tNum tDen 1 n := by
  by_cases hL : distGe w L D 1 n
  · refine ⟨L, D, hD, Int.le_refl _, Int.mul_le_mul_of_nonneg_right hLR (by omega), hL⟩
  · have hex : ∃ k : Int, iabs ((w : Int) * L - k * (D : Int)) * (n : Int) < (D : Int) := by
      apply Classical.byContradiction
      intro hno
      apply hL
      intro l
      have hnl : ¬ (iabs ((w : Int) * L - l * (D : Int)) * (n : Int) < (D : Int)) := fun h => hno ⟨l, h⟩
      rw [Int.natCast_one, Int.one_mul]
      omega
    rcases hex with ⟨k, hk⟩
    refine ⟨k * (n : Int) + 1, w * n, Nat.mul_pos (by omega) (by omega), ?_, ?_, ?_⟩
    · -- Left bound: `L * (w * n) ≤ (k * n + 1) * D`
      have h1 : ((w : Int) * L - k * (D : Int)) * (n : Int) ≤ (D : Int) := by
        have hab := le_iabs ((w : Int) * L - k * (D : Int))
        have := Int.mul_le_mul_of_nonneg_right hab (by omega : (0 : Int) ≤ (n : Int))
        omega
      rw [Int.natCast_mul, Int.add_mul, Int.one_mul]
      rw [Int.sub_mul] at h1
      have t1 : L * ((w : Int) * (n : Int)) = (w : Int) * L * (n : Int) := by ac_rfl
      have t2 : k * (n : Int) * (D : Int) = k * (D : Int) * (n : Int) := by ac_rfl
      omega
    · -- Right bound: `(k * n + 1) * D ≤ R * (w * n)`
      have h1 : (k * (D : Int) - (w : Int) * L) * (n : Int) < (D : Int) := by
        have hab := neg_le_iabs ((w : Int) * L - k * (D : Int))
        have hneg : k * (D : Int) - (w : Int) * L ≤ iabs ((w : Int) * L - k * (D : Int)) := by omega
        have := Int.mul_le_mul_of_nonneg_right hneg (by omega : (0 : Int) ≤ (n : Int))
        omega
      rw [Int.natCast_mul, Int.add_mul, Int.one_mul]
      rw [Int.sub_mul] at h1
      rw [Int.natCast_mul, Int.sub_mul] at hwide
      have t1 : k * (n : Int) * (D : Int) = k * (D : Int) * (n : Int) := by ac_rfl
      have t2 : (w : Int) * L * (n : Int) = L * ((n : Int) * (w : Int)) := by ac_rfl
      have t3 : R * ((w : Int) * (n : Int)) = R * ((n : Int) * (w : Int)) := by ac_rfl
      omega
    · -- `distGe w (k * n + 1) (w * n) 1 n`
      intro l
      rw [Int.natCast_one, Int.one_mul, Int.natCast_mul]
      have heq : (w : Int) * (k * (n : Int) + 1) - l * ((w : Int) * (n : Int)) =
          (w : Int) * (1 + (k - l) * (n : Int)) := by
        rw [Int.mul_add, Int.mul_one, Int.mul_add, Int.mul_one, Int.sub_mul, Int.mul_sub]
        have t1 : (w : Int) * (k * (n : Int)) = (w : Int) * (k * (n : Int)) := rfl
        have t2 : l * ((w : Int) * (n : Int)) = (w : Int) * (l * (n : Int)) := by ac_rfl
        omega
      rw [heq, iabs_mul, iabs_of_nonneg (by omega : (0 : Int) ≤ (w : Int))]
      have hge1 : 1 ≤ iabs (1 + (k - l) * (n : Int)) := by
        by_cases hkl : k = l
        · rw [hkl]; simp [iabs]
        · by_cases hgt : l < k
          · have h1 : (n : Int) ≤ (k - l) * (n : Int) := by
              have := Int.mul_le_mul_of_nonneg_right (show (1 : Int) ≤ k - l by omega) (by omega : (0 : Int) ≤ (n : Int))
              omega
            rw [iabs_of_nonneg (by omega)]; omega
          · have h1 : (k - l) * (n : Int) ≤ -(n : Int) := by
              have := Int.mul_le_mul_of_nonneg_right (show k - l ≤ -1 by omega) (by omega : (0 : Int) ≤ (n : Int))
              omega
            rw [iabs_of_neg (by omega)]; omega
      have hm1 := Int.mul_le_mul_of_nonneg_left hge1 (by omega : (0 : Int) ≤ (w : Int))
      rw [Int.mul_one] at hm1
      exact Int.mul_le_mul_of_nonneg_right hm1 (by omega : (0 : Int) ≤ (n : Int))

/-- Theorem 3, Part 1 (Upper half `r > n / 2`):
    If `r ∤ w`, then at `t = 1 / r` every speed in `([1..n] \ {r}) ∪ {w}` has distance `≥ 1 / n`. -/
theorem thm3_upper_half_divides {n r w : Nat} (hn : 4 ≤ n) (hr1 : 1 ≤ r) (hrn : r ≤ n)
    (hupper : n < 2 * r) (hndiv : w % r ≠ 0) :
    ∀ v, inV3 n r w v → distGe v 1 r 1 n := by
  intro v hv l
  have hv_mod : v % r ≠ 0 := by
    rcases hv with ⟨hv1, hvn, hvr⟩ | rfl
    · intro h0
      have hdiv : r ∣ v := Nat.dvd_of_mod_eq_zero h0
      rcases hdiv with ⟨q, hq⟩
      have hq1 : 1 ≤ q := by
        apply Classical.byContradiction; intro h0'; have : q = 0 := by omega
        rw [this, Nat.mul_zero] at hq; omega
      have hq_ne1 : q ≠ 1 := by intro h1; rw [h1, Nat.mul_one] at hq; omega
      have hq2 : 2 ≤ q := by omega
      have : 2 * r ≤ r * q := by rw [Nat.mul_comm r q]; exact Nat.mul_le_mul_right r hq2
      omega
    · exact hndiv
  have hrem_lo : 1 ≤ v % r := by omega
  have hrem_hi : v % r < r := Nat.mod_lt v (by omega)
  have hdiv_eq : (v : Int) * 1 = ((v / r : Nat) : Int) * (r : Int) + ((v % r : Nat) : Int) := by
    have hnat : v = (v / r) * r + v % r := by
      have := Nat.div_add_mod v r
      rw [Nat.mul_comm] at this; omega
    have hcast : ((v : Nat) : Int) = (((v / r) * r + v % r : Nat) : Int) := by rw [← hnat]
    rw [Int.natCast_add, Int.natCast_mul] at hcast
    omega
  have hrem := iabs_sub_mul_ge_of_rem (x := (v : Int) * 1) (by omega : (0 : Int) < (r : Int))
    (by omega : 0 ≤ ((v % r : Nat) : Int)) (by omega : ((v % r : Nat) : Int) < (r : Int))
    ⟨((v / r : Nat) : Int), hdiv_eq⟩ l
  have hge1 : 1 ≤ iabs ((v : Int) * 1 - l * (r : Int)) := by omega
  rw [Int.natCast_one, Int.one_mul]
  have hm := Int.mul_le_mul_of_nonneg_right hge1 (by omega : (0 : Int) ≤ (n : Int))
  rw [Int.one_mul] at hm
  omega

/-- Theorem 3, Part 2 (`r = 1` branch, all `n ≥ 6` and all `w > n`):
    There exists a rational `t ∈ [1 / (2*n), (n - 1) / n^2]` where every speed in `({2..n} ∪ {w})` has distance `≥ 1/n`. -/
theorem thm3_lower_half_r1 {n w : Nat} (hn : 6 ≤ n) (hw : n < w) :
    ∃ (tNum : Int) (tDen : Nat), 0 < tDen ∧ ∀ v, inV3 n 1 w v → distGe v tNum tDen 1 n := by
  let D : Nat := 2 * n * n
  let L : Int := (n : Int)
  let R : Int := 2 * ((n : Int) - 1)
  have hD_pos : 0 < D := by dsimp only [D]; exact Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) (by omega)
  have hwide : 2 * (D : Int) ≤ (R - L) * ((n * w : Nat) : Int) := by
    have hnat : 4 * n * n ≤ (n - 2) * (n * w) := by
      have h1 : 4 * n ≤ (n - 2) * (n + 1) := by
        have hexp : (n - 2) * (n + 1) = (n - 2) * n + (n - 2) := by rw [Nat.mul_add, Nat.mul_one]
        have h6 : 4 * n ≤ (n - 2) * n := Nat.mul_le_mul_right n (by omega)
        omega
      have h2 : (n - 2) * (n + 1) ≤ (n - 2) * w := Nat.mul_le_mul_left (n - 2) (by omega)
      have h3 : 4 * n * n ≤ (n - 2) * w * n := Nat.mul_le_mul_right n (by omega)
      have h4 : (n - 2) * w * n = (n - 2) * (n * w) := by ac_rfl
      omega
    have hcast : ((4 * n * n : Nat) : Int) ≤ (((n - 2) * (n * w) : Nat) : Int) := Int.ofNat_le.mpr hnat
    rw [Int.natCast_mul, Int.natCast_mul, Int.natCast_mul, Int.natCast_sub (by omega : 2 ≤ n), cast4, cast2] at hcast
    dsimp only [D, L, R]
    rw [Int.natCast_mul, Int.natCast_mul, cast2]
    have h24 : (2 : Int) * ((2 : Int) * (n : Int) * (n : Int)) = (4 : Int) * (n : Int) * (n : Int) := by
      have h1 : (2 : Int) * ((2 : Int) * (n : Int) * (n : Int)) = ((2 : Int) * 2) * (n : Int) * (n : Int) := by ac_rfl
      exact h1
    have hrl : 2 * ((n : Int) - 1) - (n : Int) = (n : Int) - 2 := by omega
    rw [h24, hrl]
    exact hcast
  rcases uncovered_rational_in_interval (by omega) (by omega) hD_pos (by dsimp only [L, R]; omega) hwide with
    ⟨tNum, tDen, htDen, hL, hR, hw_ge⟩
  refine ⟨tNum, tDen, htDen, ?_⟩
  intro v hv
  rcases hv with ⟨hv1, hvn, hvne1⟩ | rfl
  · -- `2 ≤ v ≤ n`: `1 / n ≤ v * tNum / tDen ≤ 1 - 1 / n`
    have hv2 : 2 ≤ v := by omega
    -- First show `tDen ≤ v * tNum * n` from `L * tDen ≤ tNum * D`
    have hlo : (tDen : Int) ≤ (v : Int) * tNum * (n : Int) := by
      have hmul := Int.mul_le_mul_of_nonneg_left hL (by omega : (0 : Int) ≤ (v : Int))
      have h2v : (2 : Int) * ((n : Int) * (tDen : Int)) ≤ (v : Int) * ((n : Int) * (tDen : Int)) :=
        Int.mul_le_mul_of_nonneg_right (by omega : (2 : Int) ≤ (v : Int)) (Int.mul_nonneg (by omega) (by omega))
      have hD_eq : (D : Int) = 2 * (n : Int) * (n : Int) := by dsimp only [D]; rw [Int.natCast_mul, Int.natCast_mul]; rfl
      dsimp only [L] at hmul
      rw [hD_eq] at hmul
      have hstep : (2 : Int) * (n : Int) * (tDen : Int) ≤ (2 : Int) * (n : Int) * ((v : Int) * tNum * (n : Int)) := by
        have t1 : (2 : Int) * (n : Int) * (tDen : Int) = 2 * ((n : Int) * (tDen : Int)) := by ac_rfl
        have t2 : (v : Int) * (tNum * (2 * (n : Int) * (n : Int))) =
            (2 : Int) * (n : Int) * ((v : Int) * tNum * (n : Int)) := by ac_rfl
        omega
      exact Int.le_of_mul_le_mul_left hstep (by omega : (0 : Int) < (2 : Int) * (n : Int))
    -- Next show `v * tNum * n ≤ (n - 1) * tDen` from `tNum * D ≤ R * tDen`
    have hhi : (v : Int) * tNum * (n : Int) ≤ ((n : Int) - 1) * (tDen : Int) := by
      have hmul := Int.mul_le_mul_of_nonneg_left hR (by omega : (0 : Int) ≤ (v : Int))
      have hvnI : (v : Int) * (R * (tDen : Int)) ≤ (n : Int) * (R * (tDen : Int)) :=
        Int.mul_le_mul_of_nonneg_right (by omega : (v : Int) ≤ (n : Int))
          (Int.mul_nonneg (by dsimp only [R]; omega) (by omega))
      have hD_eq : (D : Int) = 2 * (n : Int) * (n : Int) := by dsimp only [D]; rw [Int.natCast_mul, Int.natCast_mul]; rfl
      rw [hD_eq] at hmul
      dsimp only [R] at hmul hvnI
      have hstep : (2 : Int) * (n : Int) * ((v : Int) * tNum * (n : Int)) ≤
          (2 : Int) * (n : Int) * (((n : Int) - 1) * (tDen : Int)) := by
        have t1 : (v : Int) * (tNum * (2 * (n : Int) * (n : Int))) =
            (2 : Int) * (n : Int) * ((v : Int) * tNum * (n : Int)) := by ac_rfl
        have t2 : (n : Int) * (2 * ((n : Int) - 1) * (tDen : Int)) =
            (2 : Int) * (n : Int) * (((n : Int) - 1) * (tDen : Int)) := by ac_rfl
        omega
      exact Int.le_of_mul_le_mul_left hstep (by omega : (0 : Int) < (2 : Int) * (n : Int))
    -- Now `0 < v * tNum < tDen`
    have hvt_pos : 0 ≤ (v : Int) * tNum := by
      apply Classical.byContradiction
      intro hneg
      have : (v : Int) * tNum * (n : Int) < 0 := Int.mul_neg_of_neg_of_pos (by omega) (by omega)
      omega
    have hvt_lt : (v : Int) * tNum < (tDen : Int) := by
      have h1 : (v : Int) * tNum * (n : Int) < (tDen : Int) * (n : Int) := by
        rw [Int.sub_mul, Int.one_mul] at hhi; rw [Int.mul_comm (tDen : Int) (n : Int)]; omega
      exact Int.lt_of_mul_lt_mul_right h1 (by omega : (0 : Int) ≤ (n : Int))
    intro l
    have hrem := iabs_sub_mul_ge_of_rem (x := (v : Int) * tNum) (by omega : (0 : Int) < (tDen : Int))
      hvt_pos hvt_lt ⟨0, by simp⟩ l
    have hmul := Int.mul_le_mul_of_nonneg_right hrem (by omega : (0 : Int) ≤ (n : Int))
    rw [Int.natCast_one, Int.one_mul]
    by_cases hmin : (v : Int) * tNum ≤ (tDen : Int) - (v : Int) * tNum
    · have : min ((v : Int) * tNum) ((tDen : Int) - (v : Int) * tNum) = (v : Int) * tNum := Int.min_eq_left hmin
      rw [this] at hmul; omega
    · have : min ((v : Int) * tNum) ((tDen : Int) - (v : Int) * tNum) = (tDen : Int) - (v : Int) * tNum :=
        Int.min_eq_right (by omega)
      rw [this, Int.sub_mul] at hmul
      rw [Int.sub_mul, Int.one_mul] at hhi
      have tc : (tDen : Int) * (n : Int) = (n : Int) * (tDen : Int) := Int.mul_comm _ _
      omega
  · exact hw_ge

/-- Elementary unit existence for `r ≥ 7`: there exists `b` with `2 ≤ b ≤ r / 2` and `gcd(b, r) = 1`. -/
theorem exists_mid_unit {r : Nat} (hr : 7 ≤ r) :
    ∃ b, 2 ≤ b ∧ 2 * b ≤ r ∧ Nat.gcd b r = 1 := by
  by_cases hodd : r % 2 = 1
  · refine ⟨(r - 1) / 2, by omega, by omega, ?_⟩
    have hrel : 2 * ((r - 1) / 2) + 1 = r := by omega
    have hd1 : Nat.gcd ((r - 1) / 2) r ∣ (r - 1) / 2 := Nat.gcd_dvd_left _ _
    have hd2 : Nat.gcd ((r - 1) / 2) r ∣ r := Nat.gcd_dvd_right _ _
    have hd3 : Nat.gcd ((r - 1) / 2) r ∣ 2 * ((r - 1) / 2) := Nat.dvd_trans hd1 (Nat.dvd_mul_left _ 2)
    have hd4 : Nat.gcd ((r - 1) / 2) r ∣ 1 := by
      have := Nat.dvd_sub hd2 hd3
      have hsub : r - 2 * ((r - 1) / 2) = 1 := by omega
      rw [hsub] at this; exact this
    exact Nat.eq_one_of_dvd_one hd4
  · by_cases h4 : r % 4 = 0
    · let t : Nat := r / 4
      have ht : 2 ≤ t := by dsimp only [t]; omega
      let b : Nat := 2 * t - 1
      refine ⟨b, by dsimp only [b]; omega, by dsimp only [b, t]; omega, ?_⟩
      have hd1 : Nat.gcd b r ∣ b := Nat.gcd_dvd_left _ _
      have hd2 : Nat.gcd b r ∣ r := Nat.gcd_dvd_right _ _
      have hd3 : Nat.gcd b r ∣ 2 * b := Nat.dvd_trans hd1 (Nat.dvd_mul_left _ 2)
      have hd4 : Nat.gcd b r ∣ 2 := by
        have := Nat.dvd_sub hd2 hd3
        have hsub : r - 2 * b = 2 := by dsimp only [b, t]; omega
        rw [hsub] at this; exact this
      have hle2 : Nat.gcd b r ≤ 2 := Nat.le_of_dvd (by omega) hd4
      have hpos : 0 < Nat.gcd b r := Nat.gcd_pos_of_pos_right _ (by omega)
      have hne2 : Nat.gcd b r ≠ 2 := by
        intro h2; rw [h2] at hd1; rcases hd1 with ⟨q, hq⟩; dsimp only [b] at hq; omega
      omega
    · -- `r % 4 = 2` and `r ≥ 7` implies `r ≥ 10`, so `t = r / 4 ≥ 2` and `b = 2 * t - 1`
      let t : Nat := r / 4
      have ht : 2 ≤ t := by dsimp only [t]; omega
      let b : Nat := 2 * t - 1
      refine ⟨b, by dsimp only [b]; omega, by dsimp only [b, t]; omega, ?_⟩
      have hd1 : Nat.gcd b r ∣ b := Nat.gcd_dvd_left _ _
      have hd2 : Nat.gcd b r ∣ r := Nat.gcd_dvd_right _ _
      have hd3 : Nat.gcd b r ∣ 2 * b := Nat.dvd_trans hd1 (Nat.dvd_mul_left _ 2)
      have hd4 : Nat.gcd b r ∣ 4 := by
        have := Nat.dvd_sub hd2 hd3
        have hsub : r - 2 * b = 4 := by dsimp only [b, t]; omega
        rw [hsub] at this; exact this
      have hle4 : Nat.gcd b r ≤ 4 := Nat.le_of_dvd (by omega) hd4
      have hpos : 0 < Nat.gcd b r := Nat.gcd_pos_of_pos_right _ (by omega)
      have hodd_g : Nat.gcd b r % 2 = 1 := by
        rcases hd1 with ⟨q, hq⟩
        have hbodd : b % 2 = 1 := by dsimp only [b]; omega
        apply Classical.byContradiction; intro he
        have : Nat.gcd b r % 2 = 0 := by omega
        have : (Nat.gcd b r * q) % 2 = 0 := by rw [Nat.mul_mod, this]; simp
        rw [← hq] at this; omega
      have hne3 : Nat.gcd b r ≠ 3 := by
        intro h3; rw [h3] at hd4; rcases hd4 with ⟨q, hq⟩; omega
      omega

/-- Every rational `t = tNum / tDen` in `I_-(u) = [u/r - (n - r)/(r*n*vP), u/r - 1/(2*r*n)]`
    is uncovered (distance `≥ 1/n`) by every `v ∈ {1, ..., n} \ {r}`. -/
theorem thm3_I_minus_uncovered {n r u vP : Nat} {tNum : Int} {tDen : Nat}
    (hn : 4 ≤ n) (hr2 : 2 ≤ r) (h2r : 2 * r ≤ n)
    (hu1 : 1 ≤ u) (_hur : u < r) (hgu : Nat.gcd u r = 1)
    (_hvP_hi : vP ≤ n) (hvP_lo : n < vP + r)
    (hvP_max : ∀ v, 1 ≤ v → v ≤ n → (v * u) % r = 1 → v ≤ vP)
    (htDen : 0 < tDen)
    -- `u / r - (n - r) / (r * n * vP) ≤ tNum / tDen ≤ u / r - 1 / (2 * r * n)`
    (hL : ((u : Int) * (n : Int) * (vP : Int) - ((n - r : Nat) : Int)) * (tDen : Int) ≤
          tNum * ((r * n * vP : Nat) : Int))
    (hR : tNum * ((2 * r * n : Nat) : Int) ≤ ((2 * u * n - 1 : Nat) : Int) * (tDen : Int)) :
    ∀ v, 1 ≤ v → v ≤ n → v ≠ r → distGe v tNum tDen 1 n := by
  have hvP_pos : 0 < vP := by omega
  have hnr_lt_vP : n - r < vP := by omega
  -- Define `δ_num := u * tDen - r * tNum` so `tNum / tDen = u / r - δ_num / (r * tDen)`
  let δ : Int := (u : Int) * (tDen : Int) - (r : Int) * tNum
  have hδ_lo : (tDen : Int) ≤ 2 * (n : Int) * δ := by
    have h2un : 1 ≤ 2 * u * n := Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) (by omega)
    rw [Int.natCast_sub h2un, Int.natCast_mul, Int.natCast_mul, Int.natCast_one,
        Int.natCast_mul, Int.natCast_mul, cast2] at hR
    rw [Int.sub_mul, Int.one_mul] at hR
    dsimp only [δ]
    rw [Int.mul_sub]
    have t1 : (2 : Int) * (n : Int) * ((u : Int) * (tDen : Int)) =
        (2 : Int) * (u : Int) * (n : Int) * (tDen : Int) := by ac_rfl
    have t2 : (2 : Int) * (n : Int) * ((r : Int) * tNum) =
        tNum * ((2 : Int) * (r : Int) * (n : Int)) := by ac_rfl
    omega
  have hδ_hi : (n : Int) * (vP : Int) * δ ≤ ((n - r : Nat) : Int) * (tDen : Int) := by
    rw [Int.natCast_mul, Int.natCast_mul] at hL
    rw [Int.sub_mul] at hL
    dsimp only [δ]
    rw [Int.mul_sub]
    have t1 : (n : Int) * (vP : Int) * ((u : Int) * (tDen : Int)) =
        (u : Int) * (n : Int) * (vP : Int) * (tDen : Int) := by ac_rfl
    have t2 : (n : Int) * (vP : Int) * ((r : Int) * tNum) =
        tNum * ((r : Int) * (n : Int) * (vP : Int)) := by ac_rfl
    omega
  have hδ_pos : 0 < δ := by
    apply Classical.byContradiction
    intro hle
    have : 2 * (n : Int) * δ ≤ 0 := Int.mul_nonpos_of_nonneg_of_nonpos (by omega) (by omega)
    omega
  -- Also `v * δ * n < tDen * n` — even stronger: `v * δ < tDen` for ALL `v ≤ n`!
  have hδ_small : ∀ v, v ≤ n → (v : Int) * δ < (tDen : Int) := by
    intro v hvn
    -- `(v * δ) * (n * vP) = v * (n * vP * δ) ≤ n * (n - r) * tDen < tDen * (n * vP)`
    have h1 := Int.mul_le_mul_of_nonneg_left hδ_hi (by omega : (0 : Int) ≤ (v : Int))
    have h2 : (v : Int) * (((n - r : Nat) : Int) * (tDen : Int)) <
        (n : Int) * ((vP : Int) * (tDen : Int)) := by
      have ha : (v : Int) * ((n - r : Nat) : Int) < (n : Int) * (vP : Int) := by
        have hnat : v * (n - r) < n * vP := by
          have h1' : v * (n - r) ≤ n * (n - r) := Nat.mul_le_mul_right (n - r) hvn
          have h2' : n * (n - r) < n * vP := Nat.mul_lt_mul_of_pos_left hnr_lt_vP (by omega)
          omega
        have hcast := Int.ofNat_lt.mpr hnat
        rw [Int.natCast_mul, Int.natCast_mul] at hcast
        exact hcast
      have hb := Int.mul_lt_mul_of_pos_right ha (by omega : (0 : Int) < (tDen : Int))
      rw [Int.mul_assoc, Int.mul_assoc] at hb
      exact hb
    have hstep : ((v : Int) * δ) * ((n : Int) * (vP : Int)) < (tDen : Int) * ((n : Int) * (vP : Int)) := by
      have t1 : ((v : Int) * δ) * ((n : Int) * (vP : Int)) = (v : Int) * ((n : Int) * (vP : Int) * δ) := by ac_rfl
      have t2 : (tDen : Int) * ((n : Int) * (vP : Int)) = (n : Int) * ((vP : Int) * (tDen : Int)) := by ac_rfl
      omega
    exact Int.lt_of_mul_lt_mul_right hstep (by exact Int.mul_nonneg (by omega) (by omega))
  -- Now prove `distGe v tNum tDen 1 n` for every `v ∈ {1..n} \ {r}`
  intro v hv1 hvn hvr l
  -- Multiply by `r > 0`: `r * (v * tNum - l * tDen) = ((v * u) - r * l) * tDen - v * δ`
  suffices hscaled : (r : Int) * (tDen : Int) ≤
      iabs ((r : Int) * ((v : Int) * tNum - l * (tDen : Int))) * (n : Int) by
    rw [iabs_mul, iabs_of_nonneg (by omega : (0 : Int) ≤ (r : Int)), Int.mul_assoc] at hscaled
    rw [Int.natCast_one, Int.one_mul]
    exact Int.le_of_mul_le_mul_left hscaled (by omega : (0 : Int) < (r : Int))
  have hident : (r : Int) * ((v : Int) * tNum - l * (tDen : Int)) =
      (((v * u : Nat) : Int) * (tDen : Int) - (v : Int) * δ) - l * ((r : Int) * (tDen : Int)) := by
    dsimp only [δ]
    rw [Int.natCast_mul, Int.mul_sub, Int.mul_sub]
    have t1 : (r : Int) * ((v : Int) * tNum) = (v : Int) * ((r : Int) * tNum) := by ac_rfl
    have t2 : (r : Int) * (l * (tDen : Int)) = l * ((r : Int) * (tDen : Int)) := by ac_rfl
    have t3 : (v : Int) * (u : Int) * (tDen : Int) = (v : Int) * ((u : Int) * (tDen : Int)) := by ac_rfl
    omega
  rw [hident]
  have hrD_pos : 0 < (r : Int) * (tDen : Int) := Int.mul_pos (by omega) (by omega)
  let ρ : Nat := (v * u) % r
  have hvu_div : ((v * u : Nat) : Int) = (((v * u) / r : Nat) : Int) * (r : Int) + (ρ : Int) := by
    have hnat : v * u = (v * u) / r * r + ρ := by
      dsimp only [ρ]; have := Nat.div_add_mod (v * u) r; rw [Nat.mul_comm] at this; omega
    have hcast : ((v * u : Nat) : Int) = ((((v * u) / r) * r + ρ : Nat) : Int) := by rw [← hnat]
    rw [Int.natCast_add, Int.natCast_mul] at hcast
    exact hcast
  by_cases hρ0 : ρ = 0
  · -- Subcase 1: `r ∣ v * u`; since `gcd(u, r) = 1`, `r ∣ v`, so `v ≥ 2 * r`!
    have hrv : r ∣ v := by
      have hdiv_vu : r ∣ v * u := Nat.dvd_of_mod_eq_zero hρ0
      have hg' : Nat.gcd r u = 1 := by rw [Nat.gcd_comm]; exact hgu
      exact Nat.Coprime.dvd_of_dvd_mul_right hg' hdiv_vu
    rcases hrv with ⟨j, hj⟩
    have hj2 : 2 ≤ j := by
      have hj1 : 1 ≤ j := by
        apply Classical.byContradiction; intro h0; have : j = 0 := by omega
        rw [this, Nat.mul_zero] at hj; omega
      have hjne1 : j ≠ 1 := by intro h1; rw [h1, Nat.mul_one] at hj; omega
      omega
    have hv_ge2r : 2 * r ≤ v := by
      have := Nat.mul_le_mul_left r hj2; rw [Nat.mul_comm r 2] at this; omega
    -- Centered residue is `-(v * δ)` with `0 < v * δ < tDen` and `2 * (v * δ) ≤ r * tDen`
    have hrem_eq : ((v * u : Nat) : Int) * (tDen : Int) - (v : Int) * δ =
        (((v * u) / r : Nat) : Int) * ((r : Int) * (tDen : Int)) + (-(v : Int) * δ) := by
      rw [hvu_div, hρ0, Int.natCast_zero, Int.add_zero, Int.mul_assoc, Int.neg_mul]; omega
    have hvδ_small := hδ_small v hvn
    have h2cent : 2 * iabs (-(v : Int) * δ) ≤ (r : Int) * (tDen : Int) := by
      rw [Int.neg_mul, iabs_neg, iabs_of_nonneg (Int.mul_nonneg (by omega) (by omega))]
      have h1 : 2 * ((v : Int) * δ) < 2 * (tDen : Int) := by omega
      have h2 : 2 * (tDen : Int) ≤ (r : Int) * (tDen : Int) :=
        Int.mul_le_mul_of_nonneg_right (by omega : (2 : Int) ≤ (r : Int)) (by omega)
      omega
    have hcent := iabs_sub_mul_ge_centered hrD_pos h2cent ⟨(((v * u) / r : Nat) : Int), hrem_eq⟩ l
    rw [Int.neg_mul, iabs_neg, iabs_of_nonneg (Int.mul_nonneg (by omega) (by omega))] at hcent
    -- `v * δ * n ≥ (2 * r) * δ * n = r * (2 * n * δ) ≥ r * tDen`!
    have hlo_v : (r : Int) * (tDen : Int) ≤ (v : Int) * δ * (n : Int) := by
      have h1 := Int.mul_le_mul_of_nonneg_left hδ_lo (by omega : (0 : Int) ≤ (r : Int))
      have h2 := Int.mul_le_mul_of_nonneg_right (show (2 : Int) * (r : Int) ≤ (v : Int) by omega)
        (Int.mul_nonneg (by omega : 0 ≤ δ) (by omega : (0 : Int) ≤ (n : Int)))
      have t1 : (r : Int) * (2 * (n : Int) * δ) = 2 * (r : Int) * (δ * (n : Int)) := by ac_rfl
      have t2 : (v : Int) * (δ * (n : Int)) = (v : Int) * δ * (n : Int) := by ac_rfl
      omega
    have hmul := Int.mul_le_mul_of_nonneg_right hcent (by omega : (0 : Int) ≤ (n : Int))
    omega
  · -- Subcase 2: `1 ≤ ρ ≤ r - 1`; residue `R0 := ρ * tDen - v * δ` satisfies `0 < R0 < r * tDen`
    have hρ_lo : 1 ≤ ρ := by omega
    have hρ_hi : ρ < r := Nat.mod_lt (v * u) (by omega)
    let R0 : Int := (ρ : Int) * (tDen : Int) - (v : Int) * δ
    have hvδ_small := hδ_small v hvn
    have hR0_pos : 0 ≤ R0 := by
      dsimp only [R0]
      have : (tDen : Int) ≤ (ρ : Int) * (tDen : Int) := by
        have := Int.mul_le_mul_of_nonneg_right (by omega : (1 : Int) ≤ (ρ : Int)) (by omega : (0 : Int) ≤ (tDen : Int))
        omega
      omega
    have hR0_lt : R0 < (r : Int) * (tDen : Int) := by
      dsimp only [R0]
      have : (ρ : Int) * (tDen : Int) ≤ ((r : Int) - 1) * (tDen : Int) :=
        Int.mul_le_mul_of_nonneg_right (by omega : (ρ : Int) ≤ (r : Int) - 1) (by omega)
      have : 0 < (v : Int) * δ := Int.mul_pos (by omega) hδ_pos
      rw [Int.sub_mul, Int.one_mul] at *
      omega
    have hrem_eq : ((v * u : Nat) : Int) * (tDen : Int) - (v : Int) * δ =
        (((v * u) / r : Nat) : Int) * ((r : Int) * (tDen : Int)) + R0 := by
      dsimp only [R0]
      rw [hvu_div, Int.add_mul, Int.mul_assoc]; omega
    have hrem := iabs_sub_mul_ge_of_rem hrD_pos hR0_pos hR0_lt ⟨(((v * u) / r : Nat) : Int), hrem_eq⟩ l
    -- Show BOTH `r * tDen ≤ R0 * n` AND `r * tDen ≤ (r * tDen - R0) * n`!
    have hright_gap : (r : Int) * (tDen : Int) ≤ ((r : Int) * (tDen : Int) - R0) * (n : Int) := by
      -- `r * tDen - R0 = (r - ρ) * tDen + v * δ ≥ 1 * tDen`, and `tDen * n ≥ 2 * r * tDen ≥ r * tDen`!
      have h1 : (tDen : Int) ≤ (r : Int) * (tDen : Int) - R0 := by
        dsimp only [R0]
        have hle : (ρ : Int) * (tDen : Int) ≤ ((r : Int) - 1) * (tDen : Int) :=
          Int.mul_le_mul_of_nonneg_right (by omega) (by omega)
        have : 0 < (v : Int) * δ := Int.mul_pos (by omega) hδ_pos
        rw [Int.sub_mul, Int.one_mul] at hle
        omega
      have h2 := Int.mul_le_mul_of_nonneg_right h1 (by omega : (0 : Int) ≤ (n : Int))
      have h3 : (r : Int) * (tDen : Int) ≤ (tDen : Int) * (n : Int) := by
        have := Int.mul_le_mul_of_nonneg_right (by omega : (r : Int) ≤ (n : Int)) (by omega : (0 : Int) ≤ (tDen : Int))
        rw [Int.mul_comm (tDen : Int) (n : Int)]; exact this
      omega
    have hleft_gap : (r : Int) * (tDen : Int) ≤ R0 * (n : Int) := by
      by_cases hρ1 : ρ = 1
      · -- `ρ = 1`: `v ≤ vP`, so `v * n * δ ≤ vP * n * δ ≤ (n - r) * tDen`, hence `(tDen - v*δ)*n ≥ r*tDen`!
        have hv_le_vP : v ≤ vP := hvP_max v hv1 hvn hρ1
        have h1 : (v : Int) * δ * (n : Int) ≤ ((n - r : Nat) : Int) * (tDen : Int) := by
          have ha : (v : Int) * (δ * (n : Int)) ≤ (vP : Int) * (δ * (n : Int)) :=
            Int.mul_le_mul_of_nonneg_right (by omega : (v : Int) ≤ (vP : Int))
              (Int.mul_nonneg (by omega) (by omega))
          have t1 : (v : Int) * (δ * (n : Int)) = (v : Int) * δ * (n : Int) := by ac_rfl
          have t2 : (vP : Int) * (δ * (n : Int)) = (n : Int) * (vP : Int) * δ := by ac_rfl
          omega
        dsimp only [R0]
        rw [hρ1, Int.natCast_one, Int.one_mul, Int.sub_mul]
        rw [Int.natCast_sub (by omega : r ≤ n), Int.sub_mul] at h1
        have tc : (tDen : Int) * (n : Int) = (n : Int) * (tDen : Int) := Int.mul_comm _ _
        omega
      · -- `ρ ≥ 2`: `R0 = ρ * tDen - v * δ > 2 * tDen - tDen = tDen`, so `R0 * n > tDen * n ≥ r * tDen`!
        have hρ2 : 2 ≤ ρ := by omega
        have h1 : (tDen : Int) ≤ R0 := by
          dsimp only [R0]
          have : 2 * (tDen : Int) ≤ (ρ : Int) * (tDen : Int) :=
            Int.mul_le_mul_of_nonneg_right (by omega) (by omega)
          omega
        have h2 := Int.mul_le_mul_of_nonneg_right h1 (by omega : (0 : Int) ≤ (n : Int))
        have h3 : (r : Int) * (tDen : Int) ≤ (tDen : Int) * (n : Int) := by
          have := Int.mul_le_mul_of_nonneg_right (by omega : (r : Int) ≤ (n : Int)) (by omega : (0 : Int) ≤ (tDen : Int))
          rw [Int.mul_comm (tDen : Int) (n : Int)]; exact this
        omega
    have hmul := Int.mul_le_mul_of_nonneg_right hrem (by omega : (0 : Int) ≤ (n : Int))
    by_cases hmin : R0 ≤ (r : Int) * (tDen : Int) - R0
    · have : min R0 ((r : Int) * (tDen : Int) - R0) = R0 := Int.min_eq_left hmin
      rw [this] at hmul; omega
    · have : min R0 ((r : Int) * (tDen : Int) - R0) = (r : Int) * (tDen : Int) - R0 := Int.min_eq_right (by omega)
      rw [this] at hmul; omega

/-- Helper: given `n ≥ 14`, `2 ≤ r ≤ n / 2`, `w > n`, and a unit `u` mod `r`,
    if EVERY rational `t` has some `v ∈ inV3 n r w` with `distLt v t 1 n`,
    then BOTH `r * (n - 2) < w` AND (whenever `vP < 2 * (n - r)`) `(n - 2) * (2 * (n - r) - vP) < 4 * vP`. -/
theorem thm3_key_ineq {n r w u vP vM : Nat}
    (hn : 14 ≤ n) (hr2 : 2 ≤ r) (h2r : 2 * r ≤ n) (hw : n < w)
    (hu1 : 1 ≤ u) (hur : u < r) (hgu : Nat.gcd u r = 1)
    (hvP_hi : vP ≤ n) (hvP_lo : n < vP + r) (hvP_2 : vP < 2 * (n - r))
    (hvP_max : ∀ v, 1 ≤ v → v ≤ n → (v * u) % r = 1 → v ≤ vP)
    (hvM_hi : vM ≤ n) (hvM_lo : n < vM + r) (hvM_2 : vM < 2 * (n - r))
    (hvM_max : ∀ v, 1 ≤ v → v ≤ n → (v * u) % r = r - 1 → v ≤ vM)
    (hblr : ∀ (tNum : Int) (tDen : Nat), 0 < tDen → ∃ v, inV3 n r w v ∧ distLt v tNum tDen 1 n) :
    (n - 2) * (2 * (n - r) - vP) < 4 * vP := by
  have hvP_pos : 0 < vP := by omega
  have hvM_pos : 0 < vM := by omega
  -- Helper: every rational in `I_-(u)` must satisfy `distLt w tNum tDen 1 n`
  have hw_I_minus : ∀ (tNum : Int) (tDen : Nat), 0 < tDen →
      ((u : Int) * (n : Int) * (vP : Int) - ((n - r : Nat) : Int)) * (tDen : Int) ≤ tNum * ((r * n * vP : Nat) : Int) →
      tNum * ((2 * r * n : Nat) : Int) ≤ ((2 * u * n - 1 : Nat) : Int) * (tDen : Int) →
      distLt w tNum tDen 1 n := by
    intro tNum tDen htDen hL hR
    have hunc := thm3_I_minus_uncovered (by omega) hr2 h2r hu1 hur hgu hvP_hi hvP_lo hvP_max htDen hL hR
    rcases hblr tNum tDen htDen with ⟨v, hv, hlt⟩
    rcases hv with ⟨hv1, hvn, hvr⟩ | rfl
    · exact absurd (hunc v hv1 hvn hvr) (fun hge => by
        rcases hlt with ⟨l, hl⟩; have := hge l; omega)
    · exact hlt
  -- Helper: `t_+ = (2 * u * n + 1) / (2 * r * n)` lies in `I_+(u)`, so `distLt w (2*u*n + 1) (2*r*n) 1 n`
  have hw_tplus : distLt w ((2 * u * n + 1 : Nat) : Int) (2 * r * n) 1 n := by
    -- Map via `t ↦ 1 - t` to `I_-(r - u)`!
    let u' : Nat := r - u
    have hu'1 : 1 ≤ u' := by dsimp only [u']; omega
    have hu'r : u' < r := by dsimp only [u']; omega
    have hgu' : Nat.gcd u' r = 1 := by
      have hd1 : Nat.gcd u' r ∣ u' := Nat.gcd_dvd_left _ _
      have hd2 : Nat.gcd u' r ∣ r := Nat.gcd_dvd_right _ _
      have hd3 : Nat.gcd u' r ∣ u := by
        have hdsub := Nat.dvd_sub hd2 hd1
        have hsub : r - u' = u := by dsimp only [u']; omega
        rw [hsub] at hdsub; exact hdsub
      have hle : Nat.gcd u' r ∣ Nat.gcd u r := Nat.dvd_gcd hd3 hd2
      rw [hgu] at hle
      exact Nat.eq_one_of_dvd_one hle
    have hvM_max' : ∀ v, 1 ≤ v → v ≤ n → (v * u') % r = 1 → v ≤ vM := by
      intro v hv1 hvn hmod
      apply hvM_max v hv1 hvn
      -- `v * u + v * u' = v * r ≡ 0 (mod r)`, and `(v * u') % r = 1` implies `(v * u) % r = r - 1`
      have hsum : v * u + v * u' = v * r := by
        rw [← Nat.mul_add]
        have hadd : u + u' = r := by dsimp only [u']; omega
        rw [hadd]
      have hmod0 : (v * u + v * u') % r = 0 := by rw [hsum, Nat.mul_mod_left]
      have h1 : ((v * u) % r + (v * u') % r) % r = 0 := by rw [← Nat.add_mod]; exact hmod0
      rw [hmod] at h1
      have hlt : (v * u) % r < r := Nat.mod_lt _ (by omega)
      by_cases h0 : (v * u) % r + 1 < r
      · rw [Nat.mod_eq_of_lt h0] at h1; omega
      · omega
    have hD_pos : 0 < 2 * r * n := Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) (by omega)
    let tNum' : Int := ((2 * r * n : Nat) : Int) - ((2 * u * n + 1 : Nat) : Int)
    have htNum'_eq : tNum' = ((2 * u' * n - 1 : Nat) : Int) := by
      have h1 : 2 * u' * n + 2 * u * n = 2 * r * n := by
        have hadd : u' + u = r := by dsimp only [u']; omega
        rw [← Nat.add_mul, ← Nat.mul_add, hadd]
      have h2 : 1 ≤ 2 * u' * n := Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) (by omega)
      have hcast : ((2 * u' * n - 1 : Nat) : Int) + ((2 * u * n + 1 : Nat) : Int) = ((2 * r * n : Nat) : Int) := by
        have hnat : (2 * u' * n - 1) + (2 * u * n + 1) = 2 * r * n := by omega
        have := congrArg (fun x : Nat => (x : Int)) hnat
        rw [Int.natCast_add] at this; exact this
      dsimp only [tNum']
      omega
    have hL' : ((u' : Int) * (n : Int) * (vM : Int) - ((n - r : Nat) : Int)) * ((2 * r * n : Nat) : Int) ≤
        tNum' * ((r * n * vM : Nat) : Int) := by
      rw [htNum'_eq]
      have hnat : (2 * u' * n * vM - 2 * (n - r)) * (r * n) ≤ (2 * u' * n - 1) * (r * n * vM) := by
        -- Equivalent to `vM ≤ 2 * (n - r)`, since `2 * u' * n * vM - 2 * (n - r) ≤ 2 * u' * n * vM - vM = (2*u'*n - 1) * vM`!
        have hstep : 2 * u' * n * vM - 2 * (n - r) ≤ (2 * u' * n - 1) * vM := by
          have h1 : 1 ≤ 2 * u' * n := Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) (by omega)
          have h2 : (2 * u' * n - 1) * vM + vM = 2 * u' * n * vM := by
            have := Nat.sub_mul (2 * u' * n) 1 vM
            rw [Nat.one_mul] at this
            have : vM ≤ 2 * u' * n * vM := by
              have := Nat.mul_le_mul_right vM h1; rw [Nat.one_mul] at this; exact this
            omega
          omega
        have hm := Nat.mul_le_mul_right (r * n) hstep
        have heq : (2 * u' * n - 1) * vM * (r * n) = (2 * u' * n - 1) * (r * n * vM) := by ac_rfl
        omega
      have hcast : (((2 * u' * n * vM - 2 * (n - r)) * (r * n) : Nat) : Int) ≤
          (((2 * u' * n - 1) * (r * n * vM) : Nat) : Int) := Int.ofNat_le.mpr hnat
      have hsub_le : 2 * (n - r) ≤ 2 * u' * n * vM := by
        have h1 : 1 * n ≤ u' * n := Nat.mul_le_mul_right n hu'1
        have h2 : n * 1 ≤ u' * n * vM := Nat.mul_le_mul (by omega) (by omega)
        have h3 : 2 * n ≤ 2 * u' * n * vM := by
          have := Nat.mul_le_mul_left 2 h2
          have : 2 * (u' * n * vM) = 2 * u' * n * vM := by ac_rfl
          omega
        omega
      rw [Int.natCast_mul, Int.natCast_sub hsub_le, Int.natCast_mul, Int.natCast_mul, Int.natCast_mul, Int.natCast_mul,
          Int.natCast_mul, Int.natCast_mul, cast2] at hcast
      have hlhs_eq : ((u' : Int) * (n : Int) * (vM : Int) - ((n - r : Nat) : Int)) * ((2 * r * n : Nat) : Int) =
          (2 * (u' : Int) * (n : Int) * (vM : Int) - 2 * ((n - r : Nat) : Int)) * ((r : Int) * (n : Int)) := by
        rw [Int.natCast_mul, Int.natCast_mul, cast2, Int.sub_mul, Int.sub_mul]
        have t1 : (u' : Int) * (n : Int) * (vM : Int) * (2 * (r : Int) * (n : Int)) =
            2 * (u' : Int) * (n : Int) * (vM : Int) * ((r : Int) * (n : Int)) := by ac_rfl
        have t2 : ((n - r : Nat) : Int) * (2 * (r : Int) * (n : Int)) =
            2 * ((n - r : Nat) : Int) * ((r : Int) * (n : Int)) := by ac_rfl
        omega
      rw [hlhs_eq]
      exact hcast
    have hR' : tNum' * ((2 * r * n : Nat) : Int) ≤ ((2 * u' * n - 1 : Nat) : Int) * ((2 * r * n : Nat) : Int) := by
      rw [htNum'_eq]; exact Int.le_refl _
    have hunc := thm3_I_minus_uncovered (by omega) hr2 h2r hu'1 hu'r hgu' hvM_hi hvM_lo hvM_max' hD_pos hL' hR'
    rcases hblr ((2 * u * n + 1 : Nat) : Int) (2 * r * n) hD_pos with ⟨v, hv, hlt⟩
    rcases hv with ⟨hv1, hvn, hvr⟩ | rfl
    · exact absurd (distGe_one_sub (hunc v hv1 hvn hvr)) (fun hge => by
        rcases hlt with ⟨l, hl⟩; have := hge l; omega)
    · exact hlt
  -- Step 1: Lower bound `r * (n - 2) < w` from inner endpoints `t_- = (2*u*n - 1)/(2*r*n)` and `t_+ = (2*u*n + 1)/(2*r*n)`!
  have hw_tminus : distLt w ((2 * u * n - 1 : Nat) : Int) (2 * r * n) 1 n := by
    have hD_pos : 0 < 2 * r * n := Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) (by omega)
    have hL : ((u : Int) * (n : Int) * (vP : Int) - ((n - r : Nat) : Int)) * ((2 * r * n : Nat) : Int) ≤
        ((2 * u * n - 1 : Nat) : Int) * ((r * n * vP : Nat) : Int) := by
      have hnat : (2 * u * n * vP - 2 * (n - r)) * (r * n) ≤ (2 * u * n - 1) * (r * n * vP) := by
        have hstep : 2 * u * n * vP - 2 * (n - r) ≤ (2 * u * n - 1) * vP := by
          have h1 : 1 ≤ 2 * u * n := Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) (by omega)
          have h2 : (2 * u * n - 1) * vP + vP = 2 * u * n * vP := by
            have := Nat.sub_mul (2 * u * n) 1 vP
            rw [Nat.one_mul] at this
            have : vP ≤ 2 * u * n * vP := by
              have := Nat.mul_le_mul_right vP h1; rw [Nat.one_mul] at this; exact this
            omega
          omega
        have hm := Nat.mul_le_mul_right (r * n) hstep
        have heq : (2 * u * n - 1) * vP * (r * n) = (2 * u * n - 1) * (r * n * vP) := by ac_rfl
        omega
      have hcast : (((2 * u * n * vP - 2 * (n - r)) * (r * n) : Nat) : Int) ≤
          (((2 * u * n - 1) * (r * n * vP) : Nat) : Int) := Int.ofNat_le.mpr hnat
      have hsub_le : 2 * (n - r) ≤ 2 * u * n * vP := by
        have h1 : 1 * n ≤ u * n := Nat.mul_le_mul_right n hu1
        have h2 : n * 1 ≤ u * n * vP := Nat.mul_le_mul (by omega) (by omega)
        have h3 : 2 * n ≤ 2 * u * n * vP := by
          have := Nat.mul_le_mul_left 2 h2
          have : 2 * (u * n * vP) = 2 * u * n * vP := by ac_rfl
          omega
        omega
      rw [Int.natCast_mul, Int.natCast_sub hsub_le, Int.natCast_mul, Int.natCast_mul, Int.natCast_mul, Int.natCast_mul,
          Int.natCast_mul, Int.natCast_mul, cast2] at hcast
      have hlhs_eq : ((u : Int) * (n : Int) * (vP : Int) - ((n - r : Nat) : Int)) * ((2 * r * n : Nat) : Int) =
          (2 * (u : Int) * (n : Int) * (vP : Int) - 2 * ((n - r : Nat) : Int)) * ((r : Int) * (n : Int)) := by
        rw [Int.natCast_mul, Int.natCast_mul, cast2, Int.sub_mul, Int.sub_mul]
        have t1 : (u : Int) * (n : Int) * (vP : Int) * (2 * (r : Int) * (n : Int)) =
            2 * (u : Int) * (n : Int) * (vP : Int) * ((r : Int) * (n : Int)) := by ac_rfl
        have t2 : ((n - r : Nat) : Int) * (2 * (r : Int) * (n : Int)) =
            2 * ((n - r : Nat) : Int) * ((r : Int) * (n : Int)) := by ac_rfl
        omega
      rw [hlhs_eq]
      exact hcast
    exact hw_I_minus _ _ hD_pos hL (Int.le_refl _)
  rcases hw_tminus with ⟨mM, hmM⟩
  rcases hw_tplus with ⟨mP, hmP⟩
  rw [Int.natCast_one, Int.one_mul] at hmM hmP
  have h2un1 : 1 ≤ 2 * u * n := Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) (by omega)
  -- Rewrite `hmM` and `hmP` cleanly in terms of `w * (2 * u * n ± 1) - m * (2 * r * n)`
  have hM_bound : (w : Int) * (2 * (u : Int) * (n : Int) - 1) - mM * (2 * (r : Int) * (n : Int)) < 2 * (r : Int) := by
    rw [Int.natCast_sub h2un1, Int.natCast_mul, Int.natCast_mul, Int.natCast_one,
        Int.natCast_mul, Int.natCast_mul, cast2] at hmM
    have h1 := le_iabs ((w : Int) * (2 * (u : Int) * (n : Int) - 1) - mM * (2 * (r : Int) * (n : Int)))
    have h2 := Int.mul_le_mul_of_nonneg_right h1 (by omega : (0 : Int) ≤ (n : Int))
    have hlt : ((w : Int) * (2 * (u : Int) * (n : Int) - 1) - mM * (2 * (r : Int) * (n : Int))) * (n : Int) <
        (2 * (r : Int)) * (n : Int) := by omega
    exact Int.lt_of_mul_lt_mul_right hlt (by omega : (0 : Int) ≤ (n : Int))
  have hP_bound : mP * (2 * (r : Int) * (n : Int)) - (w : Int) * (2 * (u : Int) * (n : Int) + 1) < 2 * (r : Int) := by
    rw [Int.natCast_add, Int.natCast_mul, Int.natCast_mul, Int.natCast_one,
        Int.natCast_mul, Int.natCast_mul, cast2] at hmP
    have h1 := neg_le_iabs ((w : Int) * (2 * (u : Int) * (n : Int) + 1) - mP * (2 * (r : Int) * (n : Int)))
    have h2 := Int.mul_le_mul_of_nonneg_right h1 (by omega : (0 : Int) ≤ (n : Int))
    have hlt : (mP * (2 * (r : Int) * (n : Int)) - (w : Int) * (2 * (u : Int) * (n : Int) + 1)) * (n : Int) <
        (2 * (r : Int)) * (n : Int) := by
      have : -((w : Int) * (2 * (u : Int) * (n : Int) + 1) - mP * (2 * (r : Int) * (n : Int))) =
          mP * (2 * (r : Int) * (n : Int)) - (w : Int) * (2 * (u : Int) * (n : Int) + 1) := by omega
      rw [this] at h2; omega
    exact Int.lt_of_mul_lt_mul_right hlt (by omega : (0 : Int) ≤ (n : Int))
  have hM_lo : mM * (2 * (r : Int) * (n : Int)) - (w : Int) * (2 * (u : Int) * (n : Int) - 1) < 2 * (r : Int) := by
    rw [Int.natCast_sub h2un1, Int.natCast_mul, Int.natCast_mul, Int.natCast_one,
        Int.natCast_mul, Int.natCast_mul, cast2] at hmM
    have h1 := neg_le_iabs ((w : Int) * (2 * (u : Int) * (n : Int) - 1) - mM * (2 * (r : Int) * (n : Int)))
    have h2 := Int.mul_le_mul_of_nonneg_right h1 (by omega : (0 : Int) ≤ (n : Int))
    have hlt : (mM * (2 * (r : Int) * (n : Int)) - (w : Int) * (2 * (u : Int) * (n : Int) - 1)) * (n : Int) <
        (2 * (r : Int)) * (n : Int) := by
      have : -((w : Int) * (2 * (u : Int) * (n : Int) - 1) - mM * (2 * (r : Int) * (n : Int))) =
          mM * (2 * (r : Int) * (n : Int)) - (w : Int) * (2 * (u : Int) * (n : Int) - 1) := by omega
      rw [this] at h2; omega
    exact Int.lt_of_mul_lt_mul_right hlt (by omega : (0 : Int) ≤ (n : Int))
  have hP_hi : (w : Int) * (2 * (u : Int) * (n : Int) + 1) - mP * (2 * (r : Int) * (n : Int)) < 2 * (r : Int) := by
    rw [Int.natCast_add, Int.natCast_mul, Int.natCast_mul, Int.natCast_one,
        Int.natCast_mul, Int.natCast_mul, cast2] at hmP
    have h1 := le_iabs ((w : Int) * (2 * (u : Int) * (n : Int) + 1) - mP * (2 * (r : Int) * (n : Int)))
    have h2 := Int.mul_le_mul_of_nonneg_right h1 (by omega : (0 : Int) ≤ (n : Int))
    have hlt : ((w : Int) * (2 * (u : Int) * (n : Int) + 1) - mP * (2 * (r : Int) * (n : Int))) * (n : Int) <
        (2 * (r : Int)) * (n : Int) := by omega
    exact Int.lt_of_mul_lt_mul_right hlt (by omega : (0 : Int) ≤ (n : Int))
  -- Prove `mM + 1 ≤ mP`!
  have hm_gap : mM + 1 ≤ mP := by
    -- First `mM ≤ mP` since `w * (2un - 1) < w * (2un + 1)` gives `(mM - mP) * (2rn) < 4r < 2rn`
    have hm_le : mM ≤ mP := by
      apply Classical.byContradiction; intro hgt
      have hge1 : 1 ≤ mM - mP := by omega
      have h1 : 2 * (r : Int) * (n : Int) ≤ (mM - mP) * (2 * (r : Int) * (n : Int)) := by
        have := Int.mul_le_mul_of_nonneg_right hge1 (Int.mul_nonneg (by omega) (by omega) : 0 ≤ 2 * (r : Int) * (n : Int))
        omega
      rw [Int.sub_mul] at h1
      have hdiff : (w : Int) * (2 * (u : Int) * (n : Int) - 1) ≤ (w : Int) * (2 * (u : Int) * (n : Int) + 1) := by
        rw [Int.mul_sub, Int.mul_add, Int.mul_one]; omega
      have h4r : 4 * (r : Int) < 2 * (r : Int) * (n : Int) := by
        have := Int.mul_lt_mul_of_pos_left (show (2 : Int) < (n : Int) by omega) (by omega : (0 : Int) < 2 * (r : Int))
        omega
      omega
    -- Now rule out `mM = mP`: adding `hM_lo` and `hP_hi` gives `2 * w < 4 * r`, contradicting `w > n ≥ 2 * r`!
    apply Classical.byContradiction; intro hnot
    have heq : mM = mP := by omega
    rw [heq] at hM_lo
    rw [Int.mul_sub, Int.mul_one] at hM_lo
    rw [Int.mul_add, Int.mul_one] at hP_hi
    omega
  -- Now subtract `hM_bound` and `hP_bound` to get `r * (n - 2) < w`!
  have hw_lb : r * (n - 2) < w := by
    rw [Int.mul_sub, Int.mul_one] at hM_bound
    rw [Int.mul_add, Int.mul_one] at hP_bound
    -- `hM_bound + hP_bound`: `(mP - mM) * (2rn) - 2w < 4r`
    have h1 : 2 * (r : Int) * (n : Int) ≤ (mP - mM) * (2 * (r : Int) * (n : Int)) := by
      have := Int.mul_le_mul_of_nonneg_right (show (1 : Int) ≤ mP - mM by omega)
        (Int.mul_nonneg (by omega) (by omega) : 0 ≤ 2 * (r : Int) * (n : Int))
      omega
    rw [Int.sub_mul] at h1
    have h2 : 2 * (r : Int) * (n : Int) - 4 * (r : Int) < 2 * (w : Int) := by omega
    have h3 : (r : Int) * ((n : Int) - 2) < (w : Int) := by
      have t : 2 * (r : Int) * (n : Int) = 2 * ((r : Int) * (n : Int)) := by ac_rfl
      rw [Int.mul_sub]; omega
    have h4 : ((r * (n - 2) : Nat) : Int) < (w : Int) := by
      rw [Int.natCast_mul, Int.natCast_sub (by omega : 2 ≤ n)]; exact h3
    exact Int.ofNat_lt.mp h4
  -- Step 2: Upper bound `(2 * (n - r) - vP) * w < 4 * r * vP` via contrapositive of `uncovered_rational_in_interval` on `I_-(u)`!
  have hw_ub : (2 * (n - r) - vP) * w < 4 * r * vP := by
    apply Classical.byContradiction
    intro hnot
    have hge : 4 * r * vP ≤ (2 * (n - r) - vP) * w := by omega
    let D : Nat := 2 * r * n * vP
    let L : Int := 2 * ((u : Int) * (n : Int) * (vP : Int) - ((n - r : Nat) : Int))
    let R : Int := ((2 * u * n - 1 : Nat) : Int) * (vP : Int)
    have hD_pos : 0 < D := Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) (by omega)) (by omega)
    have hRL : R - L = ((2 * (n - r) - vP : Nat) : Int) := by
      dsimp only [R, L]
      rw [Int.natCast_sub h2un1, Int.natCast_mul, Int.natCast_mul, Int.natCast_one, Int.sub_mul, Int.one_mul,
          Int.mul_sub, Int.natCast_sub (by omega : vP ≤ 2 * (n - r)), Int.natCast_mul, cast2]
      have t1 : (2 : Int) * (u : Int) * (n : Int) * (vP : Int) = 2 * ((u : Int) * (n : Int) * (vP : Int)) := by ac_rfl
      omega
    have hwide : 2 * (D : Int) ≤ (R - L) * ((n * w : Nat) : Int) := by
      rw [hRL]
      have hnat : 2 * (2 * r * n * vP) ≤ (2 * (n - r) - vP) * (n * w) := by
        have hm := Nat.mul_le_mul_right n hge
        have t1 : 2 * (2 * r * n * vP) = 4 * r * vP * n := by ac_rfl
        have t2 : (2 * (n - r) - vP) * w * n = (2 * (n - r) - vP) * (n * w) := by ac_rfl
        omega
      have hcast := Int.ofNat_le.mpr hnat
      rw [Int.natCast_mul, Int.natCast_mul] at hcast
      exact hcast
    rcases uncovered_rational_in_interval (by omega) (by omega) hD_pos (by omega) hwide with
      ⟨tNum, tDen, htDen, htL, htR, hdist⟩
    -- Check `tNum / tDen ∈ I_-(u)`!
    have htL' : ((u : Int) * (n : Int) * (vP : Int) - ((n - r : Nat) : Int)) * (tDen : Int) ≤
        tNum * ((r * n * vP : Nat) : Int) := by
      dsimp only [L, D] at htL
      rw [Int.natCast_mul, Int.natCast_mul, Int.natCast_mul, cast2] at htL
      rw [Int.natCast_mul, Int.natCast_mul]
      have t1 : 2 * ((u : Int) * (n : Int) * (vP : Int) - ((n - r : Nat) : Int)) * (tDen : Int) =
          2 * (((u : Int) * (n : Int) * (vP : Int) - ((n - r : Nat) : Int)) * (tDen : Int)) := by ac_rfl
      have t2 : tNum * (2 * (r : Int) * (n : Int) * (vP : Int)) =
          2 * (tNum * ((r : Int) * (n : Int) * (vP : Int))) := by ac_rfl
      omega
    have htR' : tNum * ((2 * r * n : Nat) : Int) ≤ ((2 * u * n - 1 : Nat) : Int) * (tDen : Int) := by
      dsimp only [R, D] at htR
      rw [Int.natCast_mul] at htR
      have hstep : (vP : Int) * (tNum * ((2 * r * n : Nat) : Int)) ≤
          (vP : Int) * (((2 * u * n - 1 : Nat) : Int) * (tDen : Int)) := by
        have t1 : (vP : Int) * (tNum * ((2 * r * n : Nat) : Int)) = tNum * (((2 * r * n : Nat) : Int) * (vP : Int)) := by ac_rfl
        have t2 : (vP : Int) * (((2 * u * n - 1 : Nat) : Int) * (tDen : Int)) =
            ((2 * u * n - 1 : Nat) : Int) * (vP : Int) * (tDen : Int) := by ac_rfl
        omega
      exact Int.le_of_mul_le_mul_left hstep (by omega : (0 : Int) < (vP : Int))
    rcases hw_I_minus tNum tDen htDen htL' htR' with ⟨l, hl⟩
    have := hdist l
    omega
  -- Combine `r * (n - 2) < w` and `(2 * (n - r) - vP) * w < 4 * r * vP`, cancelling `r`!
  have h1 : (2 * (n - r) - vP) * (r * (n - 2)) < (2 * (n - r) - vP) * w :=
    Nat.mul_lt_mul_of_pos_left hw_lb (by omega)
  have h2 : r * ((n - 2) * (2 * (n - r) - vP)) < r * (4 * vP) := by
    have t1 : r * ((n - 2) * (2 * (n - r) - vP)) = (2 * (n - r) - vP) * (r * (n - 2)) := by ac_rfl
    have t2 : r * (4 * vP) = 4 * r * vP := by ac_rfl
    omega
  exact Nat.lt_of_mul_lt_mul_left h2

/-- Theorem 3, Part 2 (UNCONDITIONAL Resolution of Zhang Question 5.1 for ALL `n ≥ 14`, ALL `1 ≤ r ≤ n / 2`, ALL `w > n`):
    There exists a rational time `t = tNum / tDen` at which EVERY speed in `([1..n] \ {r}) ∪ {w}` has distance `≥ 1 / n`.
    In particular, NO barely-lonely (and hence NO tight) single-speed modification exists in the lower/middle half for ANY `n ≥ 14`. -/
theorem thm3_lower_half_ge14 {n r w : Nat} (hn : 14 ≤ n) (hr1 : 1 ≤ r) (h2r : 2 * r ≤ n) (hw : n < w) :
    ∃ (tNum : Int) (tDen : Nat), 0 < tDen ∧ ∀ v, inV3 n r w v → distGe v tNum tDen 1 n := by
  by_cases hr_eq1 : r = 1
  · rw [hr_eq1]; exact thm3_lower_half_r1 (by omega) hw
  · have hr2 : 2 ≤ r := by omega
    apply Classical.byContradiction
    intro hno
    have hblr : ∀ (tNum : Int) (tDen : Nat), 0 < tDen → ∃ v, inV3 n r w v ∧ distLt v tNum tDen 1 n := by
      intro tNum tDen htDen
      apply Classical.byContradiction
      intro hnone
      apply hno
      refine ⟨tNum, tDen, htDen, ?_⟩
      intro v hv
      apply Classical.byContradiction
      intro hng
      exact hnone ⟨v, hv, distLt_of_not_distGe hng⟩
    -- Helper: for any unit `b` with `1 ≤ b < r, gcd(b, r) = 1`, construct `u = b⁻¹ mod r`, `vP`, `vM`
    have hunit_bound : ∀ b, 1 ≤ b → b < r → Nat.gcd b r = 1 →
        let vP := b + r * ((n - b) / r)
        let vM := (r - b) + r * ((n - (r - b)) / r)
        vP < 2 * (n - r) → vM < 2 * (n - r) →
        (n - 2) * (2 * (n - r) - vP) < 4 * vP := by
      intro b hb1 hbr hgb vP vM hvP2 hvM2
      rcases mod_inv_exists (by omega : 2 ≤ r) hgb with ⟨u, hu1, hur, hbu_mod⟩
      have hgu : Nat.gcd u r = 1 := by
        have h1 : b * u = (b * u) / r * r + 1 := by
          have := Nat.div_add_mod (b * u) r; rw [Nat.mul_comm, hbu_mod] at this; omega
        have hd1 : Nat.gcd u r ∣ u := Nat.gcd_dvd_left _ _
        have hd2 : Nat.gcd u r ∣ r := Nat.gcd_dvd_right _ _
        have hd3 : Nat.gcd u r ∣ b * u := Nat.dvd_trans hd1 (Nat.dvd_mul_left u b)
        have hd4 : Nat.gcd u r ∣ (b * u) / r * r := Nat.dvd_trans hd2 (Nat.dvd_mul_left r _)
        have hd5 : Nat.gcd u r ∣ 1 := by
          have := Nat.dvd_sub hd3 hd4
          have hsub : b * u - (b * u) / r * r = 1 := by omega
          rw [hsub] at this; exact this
        exact Nat.eq_one_of_dvd_one hd5
      have hvP_hi : vP ≤ n := by
        dsimp only [vP]
        have := Nat.mul_div_le (n - b) r
        omega
      have hvP_lo : n < vP + r := by
        dsimp only [vP]
        have h1 := Nat.div_add_mod (n - b) r
        have h2 := Nat.mod_lt (n - b) (by omega : 0 < r)
        omega
      have hvM_hi : vM ≤ n := by
        dsimp only [vM]
        have := Nat.mul_div_le (n - (r - b)) r
        omega
      have hvM_lo : n < vM + r := by
        dsimp only [vM]
        have h1 := Nat.div_add_mod (n - (r - b)) r
        have h2 := Nat.mod_lt (n - (r - b)) (by omega : 0 < r)
        omega
      have hvP_max : ∀ v, 1 ≤ v → v ≤ n → (v * u) % r = 1 → v ≤ vP := by
        intro v hv1 hvn hvu
        -- `(v * u) % r = 1` and `(b * u) % r = 1` imply `v % r = b`!
        have hvr : v % r = b := by
          have h2 : (b * (v * u)) % r = b := by
            rw [Nat.mul_mod, hvu, Nat.mul_one, Nat.mod_mod, Nat.mod_eq_of_lt hbr]
          have h3 : (b * (v * u)) % r = v % r := by
            have heq : b * (v * u) = v * (b * u) := by ac_rfl
            rw [heq, Nat.mul_mod, hbu_mod, Nat.mul_one, Nat.mod_mod]
          omega
        have hv_eq : v = r * (v / r) + b := by have := Nat.div_add_mod v r; omega
        have hq_le : v / r ≤ (n - b) / r := by
          have : r * (v / r) ≤ n - b := by omega
          exact (Nat.le_div_iff_mul_le (by omega)).mpr (by rw [Nat.mul_comm]; exact this)
        dsimp only [vP]
        have := Nat.mul_le_mul_left r hq_le
        omega
      have hvM_max : ∀ v, 1 ≤ v → v ≤ n → (v * u) % r = r - 1 → v ≤ vM := by
        intro v hv1 hvn hvu
        have hvr : v % r = r - b := by
          have hsum : (v * u + b * u) % r = 0 := by
            rw [Nat.add_mod, hvu, hbu_mod]
            have : r - 1 + 1 = r := by omega
            rw [this, Nat.mod_self]
          have hvb_u : ((v + b) * u) % r = 0 := by rw [Nat.add_mul]; exact hsum
          have hdiv : r ∣ (v + b) * u := Nat.dvd_of_mod_eq_zero hvb_u
          have hcop : Nat.Coprime r u := by unfold Nat.Coprime; rw [Nat.gcd_comm]; exact hgu
          have hdiv_vb : r ∣ v + b := Nat.Coprime.dvd_of_dvd_mul_right hcop hdiv
          have hmod0 : (v + b) % r = 0 := Nat.mod_eq_zero_of_dvd hdiv_vb
          have h1 : (v % r + b) % r = 0 := by
            rw [Nat.add_mod, Nat.mod_eq_of_lt hbr] at hmod0; exact hmod0
          have hvlt : v % r < r := Nat.mod_lt v (by omega)
          by_cases h0 : v % r = 0
          · rw [h0, Nat.zero_add, Nat.mod_eq_of_lt hbr] at h1; omega
          · by_cases hlt : v % r + b < r
            · rw [Nat.mod_eq_of_lt hlt] at h1; omega
            · have hsub_mod : (v % r + b) % r = v % r + b - r := by
                rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
              omega
        have hv_eq : v = r * (v / r) + (r - b) := by have := Nat.div_add_mod v r; omega
        have hq_le : v / r ≤ (n - (r - b)) / r := by
          have : r * (v / r) ≤ n - (r - b) := by omega
          exact (Nat.le_div_iff_mul_le (by omega)).mpr (by rw [Nat.mul_comm]; exact this)
        dsimp only [vM]
        have := Nat.mul_le_mul_left r hq_le
        omega
      exact thm3_key_ineq hn hr2 h2r hw hu1 hur hgu hvP_hi hvP_lo hvP2 hvP_max hvM_hi hvM_lo hvM2 hvM_max hblr
    -- Now split into the 5 `(q, s)` branches where `n = q * r + s`!
    by_cases hq3 : 3 * r ≤ n
    · -- Branch 1: `q ≥ 3` (`3 * r ≤ n`); take `b = 1`
      let vP := 1 + r * ((n - 1) / r)
      let vM := (r - 1) + r * ((n - (r - 1)) / r)
      have hvP_le : vP ≤ n := by dsimp only [vP]; have := Nat.mul_div_le (n - 1) r; omega
      have hvM_le : vM ≤ n := by dsimp only [vM]; have := Nat.mul_div_le (n - (r - 1)) r; omega
      have hineq := hunit_bound 1 (by omega) (by omega) (Nat.gcd_one_left r) (by omega) (by omega)
      -- `2*(n - r) - vP ≥ n - 2*r ≥ n / 3`, i.e. `3 * (2*(n - r) - vP) ≥ n`
      have h3 : n ≤ 3 * (2 * (n - r) - vP) := by omega
      have hm1 : (n - 2) * n ≤ 3 * ((n - 2) * (2 * (n - r) - vP)) := by
        have := Nat.mul_le_mul_left (n - 2) h3
        have : (n - 2) * (3 * (2 * (n - r) - vP)) = 3 * ((n - 2) * (2 * (n - r) - vP)) := by ac_rfl
        omega
      have hm2 : 3 * ((n - 2) * (2 * (n - r) - vP)) < 3 * (4 * vP) := Nat.mul_lt_mul_of_pos_left hineq (by omega)
      have h12n : 12 * vP ≤ 12 * n := Nat.mul_le_mul_left 12 hvP_le
      have hge12 : 12 * n ≤ (n - 2) * n := Nat.mul_le_mul_right n (by omega)
      omega
    · -- `2 * r ≤ n < 3 * r`, so `n = 2 * r + s` with `0 ≤ s < r`!
      let s : Nat := n - 2 * r
      have hs_lt : s < r := by dsimp only [s]; omega
      by_cases hs3 : 3 ≤ s
      · -- Branch 2: `s ≥ 3`; take `b = 1`, so `vP = 2 * r + 1` and `2*(n - r) - vP = 2 * s - 1 ≥ 5`!
        have hvP_eq : 1 + r * ((n - 1) / r) = 2 * r + 1 := by
          have hdiv : (n - 1) / r = 2 := by
            apply Nat.div_eq_of_lt_le
            · omega
            · dsimp only [s] at hs_lt; omega
          rw [hdiv]; omega
        have hvM_le : (r - 1) + r * ((n - (r - 1)) / r) ≤ n := by
          have := Nat.mul_div_le (n - (r - 1)) r; omega
        have hineq := hunit_bound 1 (by omega) (by omega) (Nat.gcd_one_left r)
          (by rw [hvP_eq]; dsimp only [s] at hs3; omega) (by dsimp only [s] at hs3; omega)
        rw [hvP_eq] at hineq
        have h5 : 5 ≤ 2 * (n - r) - (2 * r + 1) := by dsimp only [s] at hs3; omega
        have hm := Nat.mul_le_mul_left (n - 2) h5
        have hlt : 5 * (n - 2) < 4 * (2 * r + 1) := by
          have : (n - 2) * 5 = 5 * (n - 2) := Nat.mul_comm _ _; omega
        omega
      · by_cases hs2 : s = 2
        · -- Branch 3: `s = 2` (`n = 2 * r + 2`); take `b = r - 1` so `vP = 2 * r - 1` and `2*(n - r) - vP = 5`!
          have hgb : Nat.gcd (r - 1) r = 1 := by
            have hd1 : Nat.gcd (r - 1) r ∣ r - 1 := Nat.gcd_dvd_left _ _
            have hd2 : Nat.gcd (r - 1) r ∣ r := Nat.gcd_dvd_right _ _
            have hd3 : Nat.gcd (r - 1) r ∣ 1 := by
              have hdsub := Nat.dvd_sub hd2 hd1
              have hsub1 : r - (r - 1) = 1 := by omega
              rw [hsub1] at hdsub; exact hdsub
            exact Nat.eq_one_of_dvd_one hd3
          have hr_ge6 : 6 ≤ r := by dsimp only [s] at hs2; omega
          have hvP_eq : (r - 1) + r * ((n - (r - 1)) / r) = 2 * r - 1 := by
            have hdiv : (n - (r - 1)) / r = 1 := by
              apply Nat.div_eq_of_lt_le <;> dsimp only [s] at hs2 <;> omega
            rw [hdiv]; omega
          have hvM_eq : (r - (r - 1)) + r * ((n - (r - (r - 1))) / r) = 2 * r + 1 := by
            have hdiv : (n - (r - (r - 1))) / r = 2 := by
              apply Nat.div_eq_of_lt_le <;> dsimp only [s] at hs2 <;> omega
            rw [hdiv]; omega
          have hineq := hunit_bound (r - 1) (by omega) (by omega) hgb
            (by rw [hvP_eq]; dsimp only [s] at hs2; omega) (by rw [hvM_eq]; dsimp only [s] at hs2; omega)
          rw [hvP_eq] at hineq
          have h5 : 2 * (n - r) - (2 * r - 1) = 5 := by dsimp only [s] at hs2; omega
          rw [h5] at hineq
          omega
        · by_cases hs0 : s = 0
          · -- Branch 4: `s = 0` (`n = 2 * r`, `r ≥ 7`); take `b = 1`, `vP = r + 1`, `vM = 2 * r - 1`
            have hr7 : 7 ≤ r := by dsimp only [s] at hs0; omega
            have hvP_eq : 1 + r * ((n - 1) / r) = r + 1 := by
              have hdiv : (n - 1) / r = 1 := by
                apply Nat.div_eq_of_lt_le <;> dsimp only [s] at hs0 <;> omega
              rw [hdiv]; omega
            have hvM_eq : (r - 1) + r * ((n - (r - 1)) / r) = 2 * r - 1 := by
              have hdiv : (n - (r - 1)) / r = 1 := by
                apply Nat.div_eq_of_lt_le <;> dsimp only [s] at hs0 <;> omega
              rw [hdiv]; omega
            have hineq := hunit_bound 1 (by omega) (by omega) (Nat.gcd_one_left r)
              (by rw [hvP_eq]; dsimp only [s] at hs0; omega) (by rw [hvM_eq]; dsimp only [s] at hs0; omega)
            rw [hvP_eq] at hineq
            -- `(2*r - 2) * (r - 1) < 4 * (r + 1)` contradicts `r ≥ 7` (`12 * 6 = 72 ≥ 32`)!
            have h6 : 6 * (2 * r - 2) ≤ (n - 2) * (2 * (n - r) - (r + 1)) := by
              have h1 : 2 * r - 2 ≤ n - 2 := by dsimp only [s] at hs0; omega
              have h2 : 6 ≤ 2 * (n - r) - (r + 1) := by dsimp only [s] at hs0; omega
              have := Nat.mul_le_mul h1 h2
              rw [Nat.mul_comm (2 * r - 2) 6] at this; exact this
            omega
          · -- Branch 5: `s = 1` (`n = 2 * r + 1`, `r ≥ 7`); pick unit `b` with `2 ≤ b ≤ r / 2`!
            have hs1 : s = 1 := by omega
            have hr7 : 7 ≤ r := by dsimp only [s] at hs1; omega
            rcases exists_mid_unit hr7 with ⟨b, hb2, h2b, hgb⟩
            have hvP_eq : b + r * ((n - b) / r) = r + b := by
              have hdiv : (n - b) / r = 1 := by
                apply Nat.div_eq_of_lt_le <;> dsimp only [s] at hs1 <;> omega
              rw [hdiv]; omega
            have hvM_eq : (r - b) + r * ((n - (r - b)) / r) = 2 * r - b := by
              have hdiv : (n - (r - b)) / r = 1 := by
                apply Nat.div_eq_of_lt_le <;> dsimp only [s] at hs1 <;> omega
              rw [hdiv]; omega
            have hineq := hunit_bound b (by omega) (by omega) hgb
              (by rw [hvP_eq]; dsimp only [s] at hs1; omega) (by rw [hvM_eq]; dsimp only [s] at hs1; omega)
            rw [hvP_eq] at hineq
            -- `(2*r - 1) * (r + 2 - b) < 4 * (r + b)`, but `b ≤ r/2` gives `r + 2 - b ≥ 6` and `4*(r + b) ≤ 6*r`!
            have h6 : 6 * (2 * r - 1) ≤ (n - 2) * (2 * (n - r) - (r + b)) := by
              have h1 : 2 * r - 1 ≤ n - 2 := by dsimp only [s] at hs1; omega
              have h2 : 6 ≤ 2 * (n - r) - (r + b) := by dsimp only [s] at hs1; omega
              have := Nat.mul_le_mul h1 h2
              rw [Nat.mul_comm (2 * r - 1) 6] at this; exact this
            omega

/-! ## Section 7: Theorem 4 (Multi-Runner Necessity Toward Zhang Question 5.2) -/

/-- The Goddyn-Wong criterion for runner `r` accelerated by multiplier `m` at runner count `N = n + 1`:
    every integer `b ∈ {N - r, ..., m * (N - r) - 1}` shares a nontrivial factor with `r`. -/
def satisfiesGW (N r m : Nat) : Prop :=
  ∀ b, N - r ≤ b → b < m * (N - r) → 1 < Nat.gcd b r

/-- Membership in the multi-runner accelerated baseline `([1..n] \ R) ∪ W`,
    where `R = {rk} ∪ {p.1 | p ∈ others}` and `W = {mk * rk} ∪ {p.2 * p.1 | p ∈ others}`. -/
def inV4 (n rk mk : Nat) (others : List (Nat × Nat)) (v : Nat) : Prop :=
  (1 ≤ v ∧ v ≤ n ∧ v ≠ rk ∧ ∀ p ∈ others, v ≠ p.1) ∨
  v = mk * rk ∨
  ∃ p ∈ others, v = p.2 * p.1

/-- Shared open-interval exclusion core: given `b ∈ [sk, mk * sk - 1]` with `gcd(b, rk) = 1`
    and `u = b⁻¹ mod rk`, ANY rational `t = u / rk - δ` strictly inside
    `J(b) = (u/rk - sk/(b*rk*N), u/rk - 1/(mk*rk*N))` (written `tDen = D_base * rk`, `δ_num = u * D_base - tNum`
    with `D_base < mk * N * δ_num` and `b * N * δ_num < sk * D_base`) satisfies `distGt v t 1 N`
    for `v = mk * rk` and for EVERY retained `v ∈ {1, ..., n} \ {rk}`! -/
theorem gw_interval_retained_and_self {n rk mk b u D_base : Nat} {tNum : Int}
    (hn : 6 ≤ n) (hrk_hi : rk ≤ n) (h2rk : n < 2 * rk)
    (hmk2 : 2 ≤ mk) (hmk_half : 2 * mk < n + 1)
    (hb_lo : n + 1 - rk ≤ b) (_hb_hi : b < mk * (n + 1 - rk)) (_hgb : Nat.gcd b rk = 1)
    (_hu1 : 1 ≤ u) (_hur : u < rk) (hbu_mod : (b * u) % rk = 1)
    (hDbase : 0 < D_base)
    -- `tNum / (D_base * rk) = u / rk - δ_num / (D_base * rk)` where `δ_num := u * D_base - tNum`
    (hδ_lo : (D_base : Int) < (mk : Int) * ((n + 1 : Nat) : Int) * ((u : Int) * (D_base : Int) - tNum))
    (hδ_hi : (b : Int) * ((n + 1 : Nat) : Int) * ((u : Int) * (D_base : Int) - tNum) <
             ((n + 1 - rk : Nat) : Int) * (D_base : Int)) :
    let N := n + 1
    let tDen := D_base * rk
    distGt (mk * rk) tNum tDen 1 N ∧
    ∀ v, 1 ≤ v → v ≤ n → v ≠ rk → distGt v tNum tDen 1 N := by
  let N : Nat := n + 1
  let sk : Nat := N - rk
  let tDen : Nat := D_base * rk
  let δ : Int := (u : Int) * (D_base : Int) - tNum
  have hrk4 : 4 ≤ rk := by omega
  have hsk1 : 1 ≤ sk := by dsimp only [sk, N]; omega
  have hb_pos : 0 < b := by dsimp only [sk, N] at hsk1; omega
  have htDen_pos : 0 < tDen := Nat.mul_pos hDbase (by omega)
  have hδ_pos : 0 < δ := by
    apply Classical.byContradiction
    intro hle
    have : (mk : Int) * (N : Int) * δ ≤ 0 :=
      Int.mul_nonpos_of_nonneg_of_nonpos (Int.mul_nonneg (by omega) (by omega)) (by omega)
    dsimp only [δ, N] at this; omega
  have hδ_lt_D : (N : Int) * δ < (D_base : Int) := by
    -- Since `sk ≤ b`, `sk * (N * δ) ≤ b * (N * δ) < sk * D_base`, cancel `sk > 0`!
    have h1 : (sk : Int) * ((N : Int) * δ) ≤ (b : Int) * ((N : Int) * δ) :=
      Int.mul_le_mul_of_nonneg_right (by dsimp only [sk, N]; omega) (Int.mul_nonneg (by omega) (by omega))
    have h2 : (b : Int) * ((N : Int) * δ) < (sk : Int) * (D_base : Int) := by
      dsimp only [sk, N, δ]; rw [← Int.mul_assoc]; exact hδ_hi
    exact Int.lt_of_mul_lt_mul_left (by omega : (sk : Int) * ((N : Int) * δ) < (sk : Int) * (D_base : Int))
      (by omega : (0 : Int) ≤ (sk : Int))
  constructor
  · -- Part 1: `v = mk * rk`
    intro l
    rw [Int.natCast_one, Int.one_mul]
    have hrem_eq : ((mk * rk : Nat) : Int) * tNum =
        ((mk * u : Nat) : Int) * (tDen : Int) + (-((mk : Int) * (rk : Int) * δ)) := by
      dsimp only [tDen, δ]
      rw [Int.natCast_mul, Int.natCast_mul, Int.natCast_mul, Int.mul_sub]
      have t1 : (mk : Int) * (rk : Int) * ((u : Int) * (D_base : Int)) =
          (mk : Int) * (u : Int) * ((D_base : Int) * (rk : Int)) := by ac_rfl
      have t2 : (mk : Int) * (rk : Int) * tNum = (mk : Int) * (rk : Int) * tNum := rfl
      omega
    have h2cent : 2 * iabs (-((mk : Int) * (rk : Int) * δ)) ≤ (tDen : Int) := by
      have hnn : 0 ≤ (mk : Int) * (rk : Int) * δ :=
        Int.mul_nonneg (Int.mul_nonneg (by omega) (by omega)) (by omega)
      rw [iabs_neg, iabs_of_nonneg hnn]
      -- `2 * mk * rk * δ * N = (2 * mk) * rk * (N * δ) < (2 * mk) * rk * D_base < N * rk * D_base = N * tDen`
      have h1 : (2 * (mk : Int) * (rk : Int)) * ((N : Int) * δ) <
          (2 * (mk : Int) * (rk : Int)) * (D_base : Int) :=
        Int.mul_lt_mul_of_pos_left hδ_lt_D (Int.mul_pos (by omega) (by omega))
      have h2 : (2 * (mk : Int)) * ((rk : Int) * (D_base : Int)) < (N : Int) * ((rk : Int) * (D_base : Int)) :=
        Int.mul_lt_mul_of_pos_right (by dsimp only [N]; omega) (Int.mul_pos (by omega) (by omega))
      have hstep : (2 * ((mk : Int) * (rk : Int) * δ)) * (N : Int) < (tDen : Int) * (N : Int) := by
        dsimp only [tDen]; rw [Int.natCast_mul]
        have t1 : (2 * ((mk : Int) * (rk : Int) * δ)) * (N : Int) = (2 * (mk : Int) * (rk : Int)) * ((N : Int) * δ) := by ac_rfl
        have t2 : (2 * (mk : Int) * (rk : Int)) * (D_base : Int) = (2 * (mk : Int)) * ((rk : Int) * (D_base : Int)) := by ac_rfl
        have t3 : (D_base : Int) * (rk : Int) * (N : Int) = (N : Int) * ((rk : Int) * (D_base : Int)) := by ac_rfl
        omega
      exact Int.le_of_lt (Int.lt_of_mul_lt_mul_right hstep (by omega : (0 : Int) ≤ (N : Int)))
    have hcent := iabs_sub_mul_ge_centered (by omega : (0 : Int) < (tDen : Int)) h2cent
      ⟨((mk * u : Nat) : Int), hrem_eq⟩ l
    have hnn : 0 ≤ (mk : Int) * (rk : Int) * δ :=
      Int.mul_nonneg (Int.mul_nonneg (by omega) (by omega)) (by omega)
    rw [iabs_neg, iabs_of_nonneg hnn] at hcent
    have hmul := Int.mul_le_mul_of_nonneg_right hcent (by omega : (0 : Int) ≤ (N : Int))
    -- `(mk * rk * δ) * N = rk * (mk * N * δ) > rk * D_base = tDen`!
    have hgt : (tDen : Int) < (mk : Int) * (rk : Int) * δ * (N : Int) := by
      have hm := Int.mul_lt_mul_of_pos_left hδ_lo (by omega : (0 : Int) < (rk : Int))
      dsimp only [tDen, N, δ] at hm ⊢
      rw [Int.natCast_mul]
      have t1 : (rk : Int) * (D_base : Int) = (D_base : Int) * (rk : Int) := Int.mul_comm _ _
      have t2 : (rk : Int) * ((mk : Int) * ((n + 1 : Nat) : Int) * ((u : Int) * (D_base : Int) - tNum)) =
          (mk : Int) * (rk : Int) * ((u : Int) * (D_base : Int) - tNum) * ((n + 1 : Nat) : Int) := by ac_rfl
      omega
    dsimp only [tDen, N] at hmul hgt
    omega
  · -- Part 2: retained `v ∈ {1..n} \ {rk}`
    intro v hv1 hvn hvrk l
    rw [Int.natCast_one, Int.one_mul]
    -- Scale by `rk > 0`: `rk * (v * tNum - l * tDen) = ((v * u) * tDen - v * rk * δ) - l * (rk * tDen)`
    suffices hscaled : (rk : Int) * (tDen : Int) <
        iabs ((rk : Int) * ((v : Int) * tNum - l * (tDen : Int))) * (N : Int) by
      rw [iabs_mul, iabs_of_nonneg (by omega : (0 : Int) ≤ (rk : Int)), Int.mul_assoc] at hscaled
      exact Int.lt_of_mul_lt_mul_left hscaled (by omega : (0 : Int) ≤ (rk : Int))
    have hident : (rk : Int) * ((v : Int) * tNum - l * (tDen : Int)) =
        (((v * u : Nat) : Int) * (tDen : Int) - (v : Int) * (rk : Int) * δ) - l * ((rk : Int) * (tDen : Int)) := by
      dsimp only [tDen, δ]
      rw [Int.natCast_mul, Int.natCast_mul, Int.mul_sub, Int.mul_sub]
      have t1 : (rk : Int) * ((v : Int) * tNum) = (v : Int) * (rk : Int) * tNum := by ac_rfl
      have t2 : (v : Int) * (u : Int) * ((D_base : Int) * (rk : Int)) =
          (v : Int) * (rk : Int) * ((u : Int) * (D_base : Int)) := by ac_rfl
      have t3 : (rk : Int) * (l * ((D_base : Int) * (rk : Int))) =
          l * ((rk : Int) * ((D_base : Int) * (rk : Int))) := by ac_rfl
      omega
    rw [hident]
    have hgu : Nat.gcd u rk = 1 := by
      have h1 : b * u = (b * u) / rk * rk + 1 := by
        have := Nat.div_add_mod (b * u) rk; rw [Nat.mul_comm, hbu_mod] at this; omega
      have hd1 : Nat.gcd u rk ∣ u := Nat.gcd_dvd_left _ _
      have hd2 : Nat.gcd u rk ∣ rk := Nat.gcd_dvd_right _ _
      have hd3 : Nat.gcd u rk ∣ b * u := Nat.dvd_trans hd1 (Nat.dvd_mul_left u b)
      have hd4 : Nat.gcd u rk ∣ (b * u) / rk * rk := Nat.dvd_trans hd2 (Nat.dvd_mul_left rk _)
      have hd5 : Nat.gcd u rk ∣ 1 := by
        have hdsub := Nat.dvd_sub hd3 hd4
        have hsub : b * u - (b * u) / rk * rk = 1 := by omega
        rw [hsub] at hdsub; exact hdsub
      exact Nat.eq_one_of_dvd_one hd5
    -- Since `2 * rk > n ≥ v ≥ 1` and `v ≠ rk`, `rk ∤ v`, so `ρ := (v * u) % rk ∈ {1, ..., rk - 1}`!
    let ρ : Nat := (v * u) % rk
    have hρ_pos : 1 ≤ ρ := by
      apply Classical.byContradiction; intro h0
      have hmod0 : (v * u) % rk = 0 := by dsimp only [ρ] at h0; omega
      have hdiv : rk ∣ v * u := Nat.dvd_of_mod_eq_zero hmod0
      have hcop : Nat.Coprime rk u := by unfold Nat.Coprime; rw [Nat.gcd_comm]; exact hgu
      rcases Nat.Coprime.dvd_of_dvd_mul_right hcop hdiv with ⟨q, hq⟩
      have hq1 : 1 ≤ q := by
        apply Classical.byContradiction; intro hq0; have : q = 0 := by omega
        rw [this, Nat.mul_zero] at hq; omega
      have hq2 : 2 ≤ q := by
        apply Classical.byContradiction; intro hq1'; have : q = 1 := by omega
        rw [this, Nat.mul_one] at hq; omega
      have : 2 * rk ≤ rk * q := by rw [Nat.mul_comm rk q]; exact Nat.mul_le_mul_right rk hq2
      omega
    have hρ_lt : ρ < rk := Nat.mod_lt _ (by omega)
    -- `v * rk * δ < tDen` (since `v < N` and `N * δ < D_base`)
    have hvδ_lt : (v : Int) * (rk : Int) * δ < (tDen : Int) := by
      have h1 : (v : Int) * δ < (N : Int) * δ := Int.mul_lt_mul_of_pos_right (by dsimp only [N]; omega) hδ_pos
      have h2 := Int.mul_lt_mul_of_pos_left (by omega : (v : Int) * δ < (D_base : Int)) (by omega : (0 : Int) < (rk : Int))
      dsimp only [tDen]; rw [Int.natCast_mul]
      have t1 : (rk : Int) * ((v : Int) * δ) = (v : Int) * (rk : Int) * δ := by ac_rfl
      have t2 : (rk : Int) * (D_base : Int) = (D_base : Int) * (rk : Int) := Int.mul_comm _ _
      omega
    let R0 : Int := (ρ : Int) * (tDen : Int) - (v : Int) * (rk : Int) * δ
    have hR0_pos : 0 ≤ R0 := by
      dsimp only [R0]
      have : (tDen : Int) ≤ (ρ : Int) * (tDen : Int) := by
        have := Int.mul_le_mul_of_nonneg_right (by omega : (1 : Int) ≤ (ρ : Int)) (by omega : (0 : Int) ≤ (tDen : Int))
        omega
      omega
    have hR0_lt : R0 < (rk : Int) * (tDen : Int) := by
      dsimp only [R0]
      have h1 : (ρ : Int) * (tDen : Int) ≤ ((rk : Int) - 1) * (tDen : Int) :=
        Int.mul_le_mul_of_nonneg_right (by omega) (by omega)
      have h2 : 0 < (v : Int) * (rk : Int) * δ := Int.mul_pos (Int.mul_pos (by omega) (by omega)) hδ_pos
      rw [Int.sub_mul, Int.one_mul] at h1
      omega
    have hvu_div : ((v * u : Nat) : Int) = (((v * u) / rk : Nat) : Int) * (rk : Int) + (ρ : Int) := by
      have hnat : v * u = (v * u) / rk * rk + ρ := by
        dsimp only [ρ]; have := Nat.div_add_mod (v * u) rk; rw [Nat.mul_comm] at this; omega
      have hcast : ((v * u : Nat) : Int) = ((((v * u) / rk) * rk + ρ : Nat) : Int) := by rw [← hnat]
      rw [Int.natCast_add, Int.natCast_mul] at hcast; exact hcast
    have hrem_eq : ((v * u : Nat) : Int) * (tDen : Int) - (v : Int) * (rk : Int) * δ =
        (((v * u) / rk : Nat) : Int) * ((rk : Int) * (tDen : Int)) + R0 := by
      dsimp only [R0]; rw [hvu_div, Int.add_mul, Int.mul_assoc]; omega
    have hrkD_pos : 0 < (rk : Int) * (tDen : Int) := Int.mul_pos (by omega) (by omega)
    have hrem := iabs_sub_mul_ge_of_rem hrkD_pos hR0_pos hR0_lt ⟨(((v * u) / rk : Nat) : Int), hrem_eq⟩ l
    -- Right gap: `(rk * tDen - R0) * N > rk * tDen` (since `rk * tDen - R0 > tDen` and `N > rk`)
    have hright_gap : (rk : Int) * (tDen : Int) < ((rk : Int) * (tDen : Int) - R0) * (N : Int) := by
      have h1 : (tDen : Int) ≤ (rk : Int) * (tDen : Int) - R0 := by
        dsimp only [R0]
        have hle : (ρ : Int) * (tDen : Int) ≤ ((rk : Int) - 1) * (tDen : Int) :=
          Int.mul_le_mul_of_nonneg_right (by omega) (by omega)
        have hpos : 0 < (v : Int) * (rk : Int) * δ := Int.mul_pos (Int.mul_pos (by omega) (by omega)) hδ_pos
        rw [Int.sub_mul, Int.one_mul] at hle; omega
      have h2 := Int.mul_le_mul_of_nonneg_right h1 (by omega : (0 : Int) ≤ (N : Int))
      have h3 : (rk : Int) * (tDen : Int) < (tDen : Int) * (N : Int) := by
        have := Int.mul_lt_mul_of_pos_right (by dsimp only [N]; omega : (rk : Int) < (N : Int)) (by omega : (0 : Int) < (tDen : Int))
        rw [Int.mul_comm (tDen : Int) (N : Int)]; exact this
      omega
    -- Left gap: `R0 * N > rk * tDen`!
    have hleft_gap : (rk : Int) * (tDen : Int) < R0 * (N : Int) := by
      by_cases hρ1 : ρ = 1
      · -- `ρ = 1`: `v ≡ b (mod rk)` and `v ≤ n < b + rk` forces `v ≤ b`, so `v * rk * δ * N < sk * tDen`!
        have hv_mod_b : v % rk = b % rk := by
          have h1 : (b * (v * u)) % rk = b % rk := by
            rw [Nat.mul_mod, show (v * u) % rk = 1 from hρ1, Nat.mul_one, Nat.mod_mod]
          have h2 : (b * (v * u)) % rk = v % rk := by
            have heq : b * (v * u) = v * (b * u) := by ac_rfl
            rw [heq, Nat.mul_mod, hbu_mod, Nat.mul_one, Nat.mod_mod]
          omega
        have hv_le_b : v ≤ b := by
          have hv_div : v = rk * (v / rk) + v % rk := (Nat.div_add_mod v rk).symm
          have hb_div : b = rk * (b / rk) + b % rk := (Nat.div_add_mod b rk).symm
          apply Classical.byContradiction; intro hgt
          -- If `v > b` and `v % rk = b % rk`, then `v ≥ b + rk ≥ sk + rk = N > n`, contradicting `v ≤ n`!
          have hq_lt : b / rk < v / rk := by
            apply Classical.byContradiction; intro hle
            have : rk * (v / rk) ≤ rk * (b / rk) := Nat.mul_le_mul_left rk (by omega)
            omega
          have hge_add : b + rk ≤ v := by
            have : rk * (b / rk + 1) ≤ rk * (v / rk) := Nat.mul_le_mul_left rk (by omega)
            rw [Nat.mul_add, Nat.mul_one] at this; omega
          omega
        have hvb : (v : Int) * ((rk : Int) * (N : Int) * δ) < (sk : Int) * (tDen : Int) := by
          have h1 : (v : Int) * ((N : Int) * δ) ≤ (b : Int) * ((N : Int) * δ) :=
            Int.mul_le_mul_of_nonneg_right (by omega : (v : Int) ≤ (b : Int)) (Int.mul_nonneg (by omega) (by omega))
          have h2 : (b : Int) * ((N : Int) * δ) < (sk : Int) * (D_base : Int) := by
            dsimp only [sk, N, δ]; rw [← Int.mul_assoc]; exact hδ_hi
          have h3 := Int.mul_lt_mul_of_pos_left (by omega : (v : Int) * ((N : Int) * δ) < (sk : Int) * (D_base : Int))
            (by omega : (0 : Int) < (rk : Int))
          dsimp only [tDen]; rw [Int.natCast_mul]
          have t1 : (rk : Int) * ((v : Int) * ((N : Int) * δ)) = (v : Int) * ((rk : Int) * (N : Int) * δ) := by ac_rfl
          have t2 : (rk : Int) * ((sk : Int) * (D_base : Int)) = (sk : Int) * ((D_base : Int) * (rk : Int)) := by ac_rfl
          omega
        dsimp only [R0]
        rw [hρ1, Int.natCast_one, Int.one_mul, Int.sub_mul]
        have hN_split : (tDen : Int) * (N : Int) = (rk : Int) * (tDen : Int) + (sk : Int) * (tDen : Int) := by
          have hnat : N = rk + sk := by dsimp only [sk, N]; omega
          have hcast : (N : Int) = (rk : Int) + (sk : Int) := by rw [← Int.natCast_add, ← hnat]
          rw [hcast, Int.mul_add, Int.mul_comm (tDen : Int) (rk : Int), Int.mul_comm (tDen : Int) (sk : Int)]
        have t1 : (v : Int) * (rk : Int) * δ * (N : Int) = (v : Int) * ((rk : Int) * (N : Int) * δ) := by ac_rfl
        omega
      · -- `ρ ≥ 2`: `R0 = ρ * tDen - v * rk * δ > tDen`, so `R0 * N > tDen * N > rk * tDen`!
        have h1 : (tDen : Int) < R0 := by
          dsimp only [R0]
          have : 2 * (tDen : Int) ≤ (ρ : Int) * (tDen : Int) :=
            Int.mul_le_mul_of_nonneg_right (by omega : (2 : Int) ≤ (ρ : Int)) (by omega)
          omega
        have h2 := Int.mul_lt_mul_of_pos_right h1 (by omega : (0 : Int) < (N : Int))
        have h3 : (rk : Int) * (tDen : Int) < (tDen : Int) * (N : Int) := by
          have := Int.mul_lt_mul_of_pos_right (by dsimp only [N]; omega : (rk : Int) < (N : Int)) (by omega : (0 : Int) < (tDen : Int))
          rw [Int.mul_comm (tDen : Int) (N : Int)]; exact this
        omega
    have hmul := Int.mul_le_mul_of_nonneg_right hrem (by omega : (0 : Int) ≤ (N : Int))
    by_cases hmin : R0 ≤ (rk : Int) * (tDen : Int) - R0
    · have : min R0 ((rk : Int) * (tDen : Int) - R0) = R0 := Int.min_eq_left hmin
      rw [this] at hmul; omega
    · have : min R0 ((rk : Int) * (tDen : Int) - R0) = (rk : Int) * (tDen : Int) - R0 := Int.min_eq_right (by omega)
      rw [this] at hmul; omega

/-- Theorem 4 (UNCONDITIONAL Multi-Runner Necessity Toward Zhang Question 5.2):
    For ALL `n ≥ 6` (`N = n + 1`), largest accelerated runner `rk > n / 2` with `2 * mk < N`,
    and ANY list of smaller accelerated runners `(rj, mj) ∈ others` obeying
    `mj * ((rk - rj) + (mk * (N - rk) - 1)) < rk` and minimality of `mk` among multiples of `rk`,
    tightness of `V = ([1..n] \ R) ∪ W` forces `(rk, mk)` to satisfy the Goddyn-Wong criterion! -/
theorem thm4_largest_runner_gw {n rk mk : Nat} {others : List (Nat × Nat)}
    (hn : 6 ≤ n) (hrk_hi : rk ≤ n) (h2rk : n < 2 * rk)
    (hmk2 : 2 ≤ mk) (hmk_half : 2 * mk < n + 1)
    (hothers : ∀ p ∈ others,
      1 ≤ p.1 ∧ p.1 < rk ∧ 2 ≤ p.2 ∧
      (rk ∣ p.2 * p.1 → mk * rk ≤ p.2 * p.1) ∧
      p.2 * ((rk - p.1) + (mk * (n + 1 - rk) - 1)) < rk)
    (htight : ∀ (tNum : Int) (tDen : Nat), 0 < tDen → ∃ v, inV4 n rk mk others v ∧ distLe v tNum tDen 1 (n + 1)) :
    satisfiesGW (n + 1) rk mk := by
  let N : Nat := n + 1
  let sk : Nat := N - rk
  have hrk4 : 4 ≤ rk := by omega
  have hsk1 : 1 ≤ sk := by dsimp only [sk, N]; omega
  intro b hb_lo hb_hi
  apply Classical.byContradiction
  intro hnot_gt1
  have hgcd_pos : 0 < Nat.gcd b rk := Nat.gcd_pos_of_pos_right b (by omega)
  have hgb : Nat.gcd b rk = 1 := by omega
  rcases mod_inv_exists (by omega : 2 ≤ rk) hgb with ⟨u, hu1, hur, hbu_mod⟩
  -- Pick the explicit rational midpoint of `J = (u/rk - sk/(b*rk*N), u/rk - 1/(mk*rk*N))`!
  let D_base : Nat := 2 * b * mk * N
  let δ_raw : Nat := mk * sk + b
  let tNum : Int := (u : Int) * (D_base : Int) - (δ_raw : Int)
  let tDen : Nat := D_base * rk
  have hDbase_pos : 0 < D_base :=
    Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) (by omega)) (by omega)
  have htDen_pos : 0 < tDen := Nat.mul_pos hDbase_pos (by omega)
  have hδ_eq : (u : Int) * (D_base : Int) - tNum = (δ_raw : Int) := by dsimp only [tNum]; omega
  have hδ_lo : (D_base : Int) < (mk : Int) * (N : Int) * ((u : Int) * (D_base : Int) - tNum) := by
    rw [hδ_eq]
    have hnat : 2 * b * mk * N < mk * N * (mk * sk + b) := by
      have h1 : 2 * b < mk * sk + b := by dsimp only [sk, N]; omega
      have h2 := Nat.mul_lt_mul_of_pos_left h1 (Nat.mul_pos (by omega : 0 < mk) (by omega : 0 < N))
      have t1 : mk * N * (2 * b) = 2 * b * mk * N := by ac_rfl
      omega
    have hcast := Int.ofNat_lt.mpr hnat
    dsimp only [D_base, δ_raw]
    rw [Int.natCast_mul, Int.natCast_mul] at hcast
    exact hcast
  have hδ_hi : (b : Int) * (N : Int) * ((u : Int) * (D_base : Int) - tNum) < (sk : Int) * (D_base : Int) := by
    rw [hδ_eq]
    have hnat : b * N * (mk * sk + b) < sk * (2 * b * mk * N) := by
      have h1 : mk * sk + b < 2 * mk * sk := by rw [Nat.mul_assoc]; dsimp only [sk, N]; omega
      have h2 := Nat.mul_lt_mul_of_pos_left h1 (Nat.mul_pos (by omega : 0 < b) (by omega : 0 < N))
      have t1 : b * N * (2 * mk * sk) = sk * (2 * b * mk * N) := by ac_rfl
      omega
    have hcast := Int.ofNat_lt.mpr hnat
    dsimp only [D_base, δ_raw]
    rw [Int.natCast_mul, Int.natCast_mul] at hcast
    exact hcast
  have hcore := gw_interval_retained_and_self hn hrk_hi h2rk hmk2 hmk_half hb_lo hb_hi hgb hu1 hur hbu_mod
    hDbase_pos hδ_lo hδ_hi
  rcases htight tNum tDen htDen_pos with ⟨v, hv, hle⟩
  rcases hv with ⟨hv1, hvn, hvrk, _⟩ | rfl | ⟨p, hp_mem, rfl⟩
  · -- Retained `v ∈ [1..n] \ R`: contradicts `hcore.2`
    rcases hle with ⟨l, hl⟩
    have hgt := hcore.2 v hv1 hvn hvrk l
    dsimp only [tDen] at hl
    omega
  · -- `v = mk * rk`: contradicts `hcore.1`
    rcases hle with ⟨l, hl⟩
    have hgt := hcore.1 l
    dsimp only [tDen] at hl
    omega
  · -- Other accelerated `w = p.2 * p.1` (`p ∈ others`): prove `distGt (p.2 * p.1) tNum tDen 1 N`!
    rcases hothers p hp_mem with ⟨hrj1, hrj_lt, hmj2, hmin_mk, hhyp⟩
    let rj : Nat := p.1
    let mj : Nat := p.2
    let wj : Nat := mj * rj
    let Dj : Nat := rk - rj
    have hDj1 : 1 ≤ Dj := by dsimp only [Dj, rj]; omega
    have hm1_pos : 1 ≤ mk * sk - 1 := by
      have : 2 * 1 ≤ mk * sk := Nat.mul_le_mul hmk2 hsk1; omega
    -- From `hhyp : mj * (Dj + (mk * sk - 1)) < rk`, we get `2 * mj < rk`!
    have h2mj_lt : 2 * mj < rk := by
      have h1 : 2 ≤ Dj + (mk * sk - 1) := by omega
      have h2 : mj * 2 ≤ mj * (Dj + (mk * sk - 1)) := Nat.mul_le_mul_left mj h1
      dsimp only [Dj, rj, mj, sk, N] at h2 hhyp ⊢
      omega
    -- Show `wj * rk * δ_raw * N < mj * rk * tDen`!
    have hwδ_ub : (wj : Int) * (rk : Int) * (δ_raw : Int) * (N : Int) < (mj : Int) * (rk : Int) * (tDen : Int) := by
      have hnat : wj * rk * δ_raw * N < mj * rk * tDen := by
        -- `wj * rk * δ_raw * N = mj * rj * rk * (mk * sk + b) * N < mj * rk * rk * (2 * mk * sk) * N ≤ mj * rk * rk * (2 * mk * b) * N = mj * rk * tDen`!
        have h1 : rj * δ_raw < rk * (2 * mk * sk) := by
          have ha : rj < rk := hrj_lt
          have hb' : δ_raw < 2 * mk * sk := by rw [Nat.mul_assoc]; dsimp only [δ_raw, sk, N]; omega
          have h1' : rj * δ_raw < rj * (2 * mk * sk) := Nat.mul_lt_mul_of_pos_left hb' (by omega)
          have h2' : rj * (2 * mk * sk) ≤ rk * (2 * mk * sk) := Nat.mul_le_mul_right _ (by omega)
          omega
        have h2 : rk * (2 * mk * sk) ≤ rk * (2 * mk * b) := by
          have : 2 * mk * sk ≤ 2 * mk * b := Nat.mul_le_mul_left (2 * mk) (by dsimp only [sk, N]; omega)
          exact Nat.mul_le_mul_left rk this
        have h3 := Nat.mul_lt_mul_of_pos_left (by omega : rj * δ_raw < rk * (2 * mk * b))
          (Nat.mul_pos (Nat.mul_pos (by omega : 0 < mj) (by omega : 0 < rk)) (by omega : 0 < N))
        have tl : mj * rk * N * (rj * δ_raw) = wj * rk * δ_raw * N := by dsimp only [wj]; ac_rfl
        have tr : mj * rk * N * (rk * (2 * mk * b)) = mj * rk * tDen := by dsimp only [tDen, D_base]; ac_rfl
        omega
      have hcast := Int.ofNat_lt.mpr hnat
      rw [Int.natCast_mul, Int.natCast_mul, Int.natCast_mul, Int.natCast_mul, Int.natCast_mul] at hcast
      exact hcast
    -- Prove `distGt wj tNum tDen 1 N` to contradict `hle`!
    rcases hle with ⟨l, hl⟩
    rw [Int.natCast_one, Int.one_mul] at hl
    suffices hscaled : (rk : Int) * (tDen : Int) <
        iabs ((rk : Int) * ((wj : Int) * tNum - l * (tDen : Int))) * (N : Int) by
      rw [iabs_mul, iabs_of_nonneg (by omega : (0 : Int) ≤ (rk : Int)), Int.mul_assoc] at hscaled
      have hlt := Int.lt_of_mul_lt_mul_left hscaled (by omega : (0 : Int) ≤ (rk : Int))
      dsimp only [wj, mj, rj, N] at hlt; omega
    have hident : (rk : Int) * ((wj : Int) * tNum - l * (tDen : Int)) =
        (((wj * u : Nat) : Int) * (tDen : Int) - (wj : Int) * (rk : Int) * (δ_raw : Int)) - l * ((rk : Int) * (tDen : Int)) := by
      dsimp only [tDen, tNum]
      rw [Int.natCast_mul wj u, Int.natCast_mul D_base rk, Int.mul_sub]
      have t1 : (rk : Int) * ((wj : Int) * ((u : Int) * (D_base : Int) - (δ_raw : Int))) =
          (wj : Int) * (u : Int) * ((D_base : Int) * (rk : Int)) - (wj : Int) * (rk : Int) * (δ_raw : Int) := by
        rw [Int.mul_sub, Int.mul_sub]; congr 1 <;> ac_rfl
      have t2 : (rk : Int) * (l * ((D_base : Int) * (rk : Int))) =
          l * ((rk : Int) * ((D_base : Int) * (rk : Int))) := by ac_rfl
      rw [t1, t2]
    rw [hident]
    have hrkD_pos : 0 < (rk : Int) * (tDen : Int) := Int.mul_pos (by omega) (by omega)
    let ρ : Nat := (wj * u) % rk
    have hwu_div : ((wj * u : Nat) : Int) = (((wj * u) / rk : Nat) : Int) * (rk : Int) + (ρ : Int) := by
      have hnat : wj * u = (wj * u) / rk * rk + ρ := by
        dsimp only [ρ]; have := Nat.div_add_mod (wj * u) rk; rw [Nat.mul_comm] at this; omega
      have hcast : ((wj * u : Nat) : Int) = ((((wj * u) / rk) * rk + ρ : Nat) : Int) := by rw [← hnat]
      rw [Int.natCast_add, Int.natCast_mul] at hcast; exact hcast
    by_cases hρ0 : ρ = 0
    · -- Subcase 3a (`ρ = 0`): `rk ∣ wj`, so `wj ≥ mk * rk`, and `2 * (wj * rk * δ_raw) < rk * tDen`!
      have hgu : Nat.gcd u rk = 1 := by
        have h1 : b * u = (b * u) / rk * rk + 1 := by
          have := Nat.div_add_mod (b * u) rk; rw [Nat.mul_comm, hbu_mod] at this; omega
        have hd1 : Nat.gcd u rk ∣ u := Nat.gcd_dvd_left _ _
        have hd2 : Nat.gcd u rk ∣ rk := Nat.gcd_dvd_right _ _
        have hd3 : Nat.gcd u rk ∣ b * u := Nat.dvd_trans hd1 (Nat.dvd_mul_left u b)
        have hd4 : Nat.gcd u rk ∣ (b * u) / rk * rk := Nat.dvd_trans hd2 (Nat.dvd_mul_left rk _)
        have hd5 : Nat.gcd u rk ∣ 1 := by
          have hdsub := Nat.dvd_sub hd3 hd4
          have hsub : b * u - (b * u) / rk * rk = 1 := by omega
          rw [hsub] at hdsub; exact hdsub
        exact Nat.eq_one_of_dvd_one hd5
      have hrk_div_wj : rk ∣ wj := by
        have hdiv : rk ∣ wj * u := Nat.dvd_of_mod_eq_zero hρ0
        have hcop : Nat.Coprime rk u := by unfold Nat.Coprime; rw [Nat.gcd_comm]; exact hgu
        exact Nat.Coprime.dvd_of_dvd_mul_right hcop hdiv
      have hwj_ge : mk * rk ≤ wj := hmin_mk hrk_div_wj
      have hrem_eq : ((wj * u : Nat) : Int) * (tDen : Int) - (wj : Int) * (rk : Int) * (δ_raw : Int) =
          (((wj * u) / rk : Nat) : Int) * ((rk : Int) * (tDen : Int)) + (-((wj : Int) * (rk : Int) * (δ_raw : Int))) := by
        rw [hwu_div, hρ0, Int.natCast_zero, Int.add_zero, Int.mul_assoc]; omega
      have h2cent : 2 * iabs (-((wj : Int) * (rk : Int) * (δ_raw : Int))) ≤ (rk : Int) * (tDen : Int) := by
        have hnn : 0 ≤ (wj : Int) * (rk : Int) * (δ_raw : Int) :=
          Int.mul_nonneg (Int.mul_nonneg (by omega) (by omega)) (by omega)
        rw [iabs_neg, iabs_of_nonneg hnn]
        -- `2 * (wj * rk * δ_raw) * N < 2 * mj * rk * tDen < N * rk * tDen`!
        have h1 : 2 * ((wj : Int) * (rk : Int) * (δ_raw : Int) * (N : Int)) <
            2 * ((mj : Int) * (rk : Int) * (tDen : Int)) := by omega
        have h2 : (2 * (mj : Int)) * ((rk : Int) * (tDen : Int)) < (N : Int) * ((rk : Int) * (tDen : Int)) :=
          Int.mul_lt_mul_of_pos_right (by dsimp only [N]; omega) hrkD_pos
        have hstep : (2 * ((wj : Int) * (rk : Int) * (δ_raw : Int))) * (N : Int) < ((rk : Int) * (tDen : Int)) * (N : Int) := by
          have t1 : (2 * ((wj : Int) * (rk : Int) * (δ_raw : Int))) * (N : Int) =
              2 * ((wj : Int) * (rk : Int) * (δ_raw : Int) * (N : Int)) := by ac_rfl
          have t2 : 2 * ((mj : Int) * (rk : Int) * (tDen : Int)) =
              (2 * (mj : Int)) * ((rk : Int) * (tDen : Int)) := by ac_rfl
          have t3 : ((rk : Int) * (tDen : Int)) * (N : Int) = (N : Int) * ((rk : Int) * (tDen : Int)) := Int.mul_comm _ _
          omega
        exact Int.le_of_lt (Int.lt_of_mul_lt_mul_right hstep (by omega : (0 : Int) ≤ (N : Int)))
      have hcent := iabs_sub_mul_ge_centered hrkD_pos h2cent ⟨(((wj * u) / rk : Nat) : Int), hrem_eq⟩ l
      have hnn : 0 ≤ (wj : Int) * (rk : Int) * (δ_raw : Int) :=
        Int.mul_nonneg (Int.mul_nonneg (by omega) (by omega)) (by omega)
      rw [iabs_neg, iabs_of_nonneg hnn] at hcent
      have hmul := Int.mul_le_mul_of_nonneg_right hcent (by omega : (0 : Int) ≤ (N : Int))
      -- `wj * rk * δ_raw * N ≥ (mk * rk) * rk * (2 * b + 1) * N > rk * tDen`!
      have hlb : (rk : Int) * (tDen : Int) < (wj : Int) * (rk : Int) * (δ_raw : Int) * (N : Int) := by
        have hnat : rk * tDen < wj * rk * δ_raw * N := by
          have h1 : 2 * b < δ_raw := by dsimp only [δ_raw, sk, N]; omega
          have h2 : mk * rk * rk * (2 * b) * N < mk * rk * rk * δ_raw * N := by
            have ha := Nat.mul_lt_mul_of_pos_left h1 (Nat.mul_pos (Nat.mul_pos (by omega : 0 < mk) (by omega : 0 < rk)) (by omega : 0 < rk))
            exact Nat.mul_lt_mul_of_pos_right ha (by omega : 0 < N)
          have h3 : mk * rk * rk * δ_raw * N ≤ wj * rk * δ_raw * N :=
            Nat.mul_le_mul_right N (Nat.mul_le_mul_right δ_raw (Nat.mul_le_mul_right rk hwj_ge))
          have teq : mk * rk * rk * (2 * b) * N = rk * tDen := by dsimp only [tDen, D_base]; ac_rfl
          omega
        have hcast := Int.ofNat_lt.mpr hnat
        rw [Int.natCast_mul, Int.natCast_mul, Int.natCast_mul, Int.natCast_mul] at hcast
        exact hcast
      omega
    · -- Subcase 3b (`1 ≤ ρ < rk`): prove `mj + 1 ≤ ρ`, whence `R0 * N > rk * tDen` and `(rk * tDen - R0) * N > rk * tDen`!
      have hρ_lo : 1 ≤ ρ := by omega
      have hρ_hi : ρ < rk := Nat.mod_lt _ (by omega)
      have hρ_ge : mj + 1 ≤ ρ := by
        apply Classical.byContradiction
        intro hle
        -- `wj * u ≡ ρ (mod rk)` and `rj + Dj = rk` imply `rk ∣ (mj * Dj + ρ * b)`!
        have hmod_sum : (mj * Dj * u + wj * u) % rk = 0 := by
          have heq : mj * Dj * u + wj * u = mj * rk * u := by
            dsimp only [wj, Dj, rj]
            have hsum1 : mj * (rk - p.1) + mj * p.1 = mj * rk := by
              have hadd : rk - p.1 + p.1 = rk := by omega
              rw [← Nat.mul_add, hadd]
            rw [← Nat.add_mul, hsum1]
          rw [heq]
          have : mj * rk * u = rk * (mj * u) := by ac_rfl
          rw [this, Nat.mul_mod_right]
        have hmod_ρ : (mj * Dj * u + ρ) % rk = 0 := by
          have h1 : (mj * Dj * u + ρ) % rk = (mj * Dj * u + wj * u) % rk := by
            dsimp only [ρ]; rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
          rw [h1, hmod_sum]
        have hmod_b : (mj * Dj + ρ * b) % rk = 0 := by
          have h1 : (b * (mj * Dj * u + ρ)) % rk = 0 := by
            rw [Nat.mul_mod, hmod_ρ, Nat.mul_zero, Nat.zero_mod]
          have h2 : b * (mj * Dj * u + ρ) = (mj * Dj) * (b * u) + ρ * b := by
            rw [Nat.mul_add]; congr 1 <;> ac_rfl
          rw [h2, Nat.add_mod, Nat.mul_mod (mj * Dj) (b * u), hbu_mod, Nat.mul_one, Nat.mod_mod, ← Nat.add_mod] at h1
          exact h1
        have hpos_sum : 0 < mj * Dj + ρ * b := by
          have : 1 * 1 ≤ mj * Dj := Nat.mul_le_mul (by omega) hDj1; omega
        have hrk_le : rk ≤ mj * Dj + ρ * b :=
          Nat.le_of_dvd hpos_sum (Nat.dvd_of_mod_eq_zero hmod_b)
        have hρb_le : ρ * b ≤ mj * (mk * sk - 1) :=
          Nat.mul_le_mul (by omega : ρ ≤ mj) (by dsimp only [sk, N]; omega)
        have htot : mj * Dj + ρ * b ≤ mj * (Dj + (mk * sk - 1)) := by
          rw [Nat.mul_add]; omega
        dsimp only [Dj, mj, rj, sk, N] at hrk_le htot hhyp
        omega
      let R0 : Int := (ρ : Int) * (tDen : Int) - (wj : Int) * (rk : Int) * (δ_raw : Int)
      have hleft_gap : (rk : Int) * (tDen : Int) < R0 * (N : Int) := by
        -- `R0 * N = ρ * tDen * N - wj * rk * δ_raw * N > (mj + 1) * tDen * rk - mj * rk * tDen = rk * tDen`!
        dsimp only [R0]
        rw [Int.sub_mul]
        have h1 : ((mj : Int) + 1) * ((rk : Int) * (tDen : Int)) ≤ (ρ : Int) * ((N : Int) * (tDen : Int)) := by
          have ha : ((mj : Int) + 1) * (rk : Int) ≤ (ρ : Int) * (N : Int) := by
            have h1' : ((mj : Int) + 1) * (rk : Int) ≤ (ρ : Int) * (rk : Int) :=
              Int.mul_le_mul_of_nonneg_right (by omega) (by omega)
            have h2' : (ρ : Int) * (rk : Int) ≤ (ρ : Int) * (N : Int) :=
              Int.mul_le_mul_of_nonneg_left (by dsimp only [N]; omega) (by omega)
            omega
          have hb' := Int.mul_le_mul_of_nonneg_right ha (by omega : (0 : Int) ≤ (tDen : Int))
          rw [Int.mul_assoc, Int.mul_assoc] at hb'
          exact hb'
        rw [Int.add_mul, Int.one_mul] at h1
        have t1 : (ρ : Int) * (tDen : Int) * (N : Int) = (ρ : Int) * ((N : Int) * (tDen : Int)) := by ac_rfl
        have t2 : (mj : Int) * ((rk : Int) * (tDen : Int)) = (mj : Int) * (rk : Int) * (tDen : Int) := by ac_rfl
        omega
      have hR0_pos : 0 ≤ R0 := by
        apply Classical.byContradiction; intro hneg
        have : R0 * (N : Int) < 0 := Int.mul_neg_of_neg_of_pos (by omega) (by omega)
        omega
      have hR0_lt : R0 < (rk : Int) * (tDen : Int) := by
        dsimp only [R0]
        have h1 : (ρ : Int) * (tDen : Int) ≤ ((rk : Int) - 1) * (tDen : Int) :=
          Int.mul_le_mul_of_nonneg_right (by omega) (by omega)
        have h2 : 0 < (wj : Int) * (rk : Int) * (δ_raw : Int) :=
          Int.mul_pos (Int.mul_pos (by dsimp only [wj]; exact Int.ofNat_lt.mpr (Nat.mul_pos (by omega) (by omega))) (by omega))
            (by dsimp only [δ_raw]; omega)
        rw [Int.sub_mul, Int.one_mul] at h1
        omega
      have hrem_eq : ((wj * u : Nat) : Int) * (tDen : Int) - (wj : Int) * (rk : Int) * (δ_raw : Int) =
          (((wj * u) / rk : Nat) : Int) * ((rk : Int) * (tDen : Int)) + R0 := by
        dsimp only [R0]; rw [hwu_div, Int.add_mul, Int.mul_assoc]; omega
      have hrem := iabs_sub_mul_ge_of_rem hrkD_pos hR0_pos hR0_lt ⟨(((wj * u) / rk : Nat) : Int), hrem_eq⟩ l
      have hright_gap : (rk : Int) * (tDen : Int) < ((rk : Int) * (tDen : Int) - R0) * (N : Int) := by
        have h1 : (tDen : Int) ≤ (rk : Int) * (tDen : Int) - R0 := by
          dsimp only [R0]
          have hle : (ρ : Int) * (tDen : Int) ≤ ((rk : Int) - 1) * (tDen : Int) :=
            Int.mul_le_mul_of_nonneg_right (by omega) (by omega)
          have hpos : 0 < (wj : Int) * (rk : Int) * (δ_raw : Int) :=
            Int.mul_pos (Int.mul_pos (by dsimp only [wj]; exact Int.ofNat_lt.mpr (Nat.mul_pos (by omega) (by omega))) (by omega))
              (by dsimp only [δ_raw]; omega)
          rw [Int.sub_mul, Int.one_mul] at hle; omega
        have h2 := Int.mul_le_mul_of_nonneg_right h1 (by omega : (0 : Int) ≤ (N : Int))
        have h3 : (rk : Int) * (tDen : Int) < (tDen : Int) * (N : Int) := by
          have := Int.mul_lt_mul_of_pos_right (by dsimp only [N]; omega : (rk : Int) < (N : Int)) (by omega : (0 : Int) < (tDen : Int))
          rw [Int.mul_comm (tDen : Int) (N : Int)]; exact this
        omega
      have hmul := Int.mul_le_mul_of_nonneg_right hrem (by omega : (0 : Int) ≤ (N : Int))
      by_cases hmin : R0 ≤ (rk : Int) * (tDen : Int) - R0
      · have : min R0 ((rk : Int) * (tDen : Int) - R0) = R0 := Int.min_eq_left hmin
        rw [this] at hmul; omega
      · have : min R0 ((rk : Int) * (tDen : Int) - R0) = (rk : Int) * (tDen : Int) - R0 := Int.min_eq_right (by omega)
        rw [this] at hmul; omega

/-! ## Section 8: Theorems 5 & 6 Algebraic Cores and Concrete Kernel Witnesses -/

/-- Theorem 5 Cancellation Identity: for `r1 + s1 = N`, `r2 + s2 = N`, `r1 + Δ = r2`,
    `r2 * s1 = Δ * N + s2 * r1`. -/
theorem thm5_cancellation_identity {N r1 r2 s1 s2 Δ : Nat}
    (h1 : r1 + s1 = N) (h2 : r2 + s2 = N) (h3 : r1 + Δ = r2) :
    r2 * s1 = Δ * N + s2 * r1 := by
  have hs1 : s1 = s2 + Δ := by omega
  have hr2 : r2 = r1 + Δ := by omega
  have hN : N = r1 + s2 + Δ := by omega
  rw [hs1, hr2, hN, Nat.add_mul, Nat.mul_add, Nat.mul_add, Nat.mul_add, Nat.mul_add]
  have t1 : r1 * s2 = s2 * r1 := Nat.mul_comm _ _
  have t2 : Δ * r1 = r1 * Δ := Nat.mul_comm _ _
  have t3 : Δ * s2 = s2 * Δ := Nat.mul_comm _ _
  omega

/-- Theorem 5 (Step 1): Under the top-end window hypotheses for `k = 2`,
    the larger accelerated runner `(r2, m2)` satisfies the Goddyn-Wong criterion. -/
theorem thm5_top_end_r2_gw {n r1 r2 m1 m2 : Nat}
    (hn : 6 ≤ n) (hr1 : 1 ≤ r1) (hr12 : r1 < r2) (hr2 : r2 ≤ n)
    (hm1 : 2 ≤ m1) (hm2 : 2 ≤ m2) (_hneq : m1 * r1 ≠ m2 * r2)
    (hwin1 : m1 * ((r2 - r1) + (m2 * (n + 1 - r2) - 1)) < r2)
    (hwin2 : (m1 + m2) * (n + 1 - r1) ≤ r1)
    (htight : ∀ (tNum : Int) (tDen : Nat), 0 < tDen →
      ∃ v, inV4 n r2 m2 [(r1, m1)] v ∧ distLe v tNum tDen 1 (n + 1)) :
    satisfiesGW (n + 1) r2 m2 := by
  have h2r2 : n < 2 * r2 := by
    have h4 : 4 * (n + 1 - r1) ≤ (m1 + m2) * (n + 1 - r1) := Nat.mul_le_mul_right _ (by omega)
    omega
  have hm2_half : 2 * m2 < n + 1 := by
    have h1 : 1 ≤ n + 1 - r1 := by omega
    have h2 : (m1 + m2) * 1 ≤ (m1 + m2) * (n + 1 - r1) := Nat.mul_le_mul_left _ h1
    have h3 : 2 * m2 ≤ (m1 + m2) * (n + 1 - r1) := by
      have hs1_2 : 2 ≤ n + 1 - r1 := by omega
      have ha : (m1 + m2) * 2 ≤ (m1 + m2) * (n + 1 - r1) := Nat.mul_le_mul_left _ hs1_2
      omega
    omega
  apply thm4_largest_runner_gw hn hr2 h2r2 hm2 hm2_half _ htight
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rw [hp]
  refine ⟨hr1, hr12, hm1, ?_, hwin1⟩
  intro hdiv
  -- If `r2 ∣ m1 * r1`, show `m1 * r1 < m2 * r2` is impossible? Wait: `m1 * r1 < r2 * (m1)`...
  -- Actually `m1 * r1 = q * r2`: since `r2 > r1`, `q < m1`; wait: `m1 * (r2 - r1 + m2 * s2 - 1) < r2`!
  -- Could `m2 * r2 ≤ m1 * r1`? Check: we only need `r2 ∣ m1 * r1 → m2 * r2 ≤ m1 * r1`!
  -- Wait: `m1 * (r2 - r1) < r2`, so `m1 * r2 - m1 * r1 < r2`, i.e., `(m1 - 1) * r2 < m1 * r1 < m1 * r2`!!
  -- Therefore `m1 * r1` CANNOT BE A MULTIPLE OF `r2` AT ALL!! (It sits strictly between `(m1 - 1) * r2` and `m1 * r2`!)
  exfalso
  rcases hdiv with ⟨q, hq⟩
  have hlt1 : m1 * (r2 - r1) < r2 := by
    have h1 : 1 ≤ m2 * (n + 1 - r2) - 1 := by
      have : 2 * 1 ≤ m2 * (n + 1 - r2) := Nat.mul_le_mul hm2 (by omega); omega
    have h2 : m1 * (r2 - r1) ≤ m1 * ((r2 - r1) + (m2 * (n + 1 - r2) - 1)) := Nat.mul_le_mul_left m1 (by omega)
    omega
  have hsub_eq : m1 * r2 = m1 * r1 + m1 * (r2 - r1) := by
    have hadd : r1 + (r2 - r1) = r2 := by omega
    rw [← Nat.mul_add, hadd]
  have hlt_hi : r2 * q < r2 * m1 := by
    rw [← hq, Nat.mul_comm r2 m1]; exact Nat.mul_lt_mul_of_pos_left hr12 (by omega)
  have hgt_lo : r2 * (m1 - 1) < r2 * q := by
    rw [← hq]
    have hsum : r2 * (m1 - 1) + r2 = m1 * r2 := by
      rw [Nat.mul_comm r2 (m1 - 1)]
      have h1 := Nat.sub_mul m1 1 r2
      rw [Nat.one_mul] at h1
      have hle : r2 ≤ m1 * r2 := by have := Nat.mul_le_mul_right r2 (by omega : 1 ≤ m1); rw [Nat.one_mul] at this; exact this
      omega
    have hlt_add : r2 * (m1 - 1) + r2 < m1 * r1 + r2 := by
      rw [hsum, hsub_eq]
      exact Nat.add_lt_add_left hlt1 (m1 * r1)
    exact Nat.lt_of_add_lt_add_right hlt_add
  have hq_lt : q < m1 := Nat.lt_of_mul_lt_mul_left hlt_hi
  have hq_gt : m1 - 1 < q := Nat.lt_of_mul_lt_mul_left hgt_lo
  omega

/-- Theorem 5 (Step 2 — Exact Diophantine Locking of `B_1`):
    Under the top-end window hypotheses `(m1 + m2) * s1 ≤ r1`, every `b ∈ [s1, m1 * s1 - 1]` with `gcd(b, r1) = 1`
    satisfies `m2 * s2 ≤ b`, `b ∣ (m2 * Δ)`, and `(m2 * Δ) * m1 < b * (m1 + m2)`.
    Consequently, NO integer `x ∈ [s1, 2 * s1 - 1]` with `gcd(x, r1) = 1` and `gcd(x, Δ) = 1` can exist! -/
theorem thm5_b1_constraints {n r1 r2 m1 m2 b : Nat}
    (hn : 6 ≤ n) (hr1 : 1 ≤ r1) (hr12 : r1 < r2) (hr2 : r2 ≤ n)
    (hm1 : 2 ≤ m1) (hm2 : 2 ≤ m2)
    (hwin2 : (m1 + m2) * (n + 1 - r1) ≤ r1)
    (htight : ∀ (tNum : Int) (tDen : Nat), 0 < tDen →
      ∃ v, inV4 n r2 m2 [(r1, m1)] v ∧ distLe v tNum tDen 1 (n + 1))
    (hb_lo : n + 1 - r1 ≤ b) (hb_hi : b < m1 * (n + 1 - r1)) (hgb : Nat.gcd b r1 = 1) :
    let N := n + 1
    let s2 := N - r2
    let Δ := r2 - r1
    m2 * s2 ≤ b ∧ b ∣ (m2 * Δ) ∧ (m2 * Δ) * m1 < b * (m1 + m2) := by
  let N : Nat := n + 1
  let s1 : Nat := N - r1
  let s2 : Nat := N - r2
  let Δ : Nat := r2 - r1
  let w2 : Nat := m2 * r2
  have hs1_ge2 : 2 ≤ s1 := by dsimp only [s1, N]; omega
  have hs2_ge1 : 1 ≤ s2 := by dsimp only [s2, N]; omega
  have hΔ_pos : 1 ≤ Δ := by dsimp only [Δ]; omega
  have h2r1 : n < 2 * r1 := by
    have h4 : 4 * s1 ≤ (m1 + m2) * s1 := Nat.mul_le_mul_right s1 (by omega)
    dsimp only [s1, N] at h4 ⊢; omega
  have hr1_ge8 : 8 ≤ r1 := by
    have h1 : 4 * 2 ≤ (m1 + m2) * s1 := Nat.mul_le_mul (by omega) hs1_ge2
    dsimp only [s1, N] at h1; omega
  have hm1_half : 2 * m1 < N := by
    have h1 : m1 * 2 ≤ (m1 + m2) * s1 := Nat.mul_le_mul (by omega) hs1_ge2
    dsimp only [s1, N] at h1 ⊢; omega
  have hb_pos : 0 < b := by dsimp only [s1, N] at hs1_ge2; omega
  rcases mod_inv_exists (by omega : 2 ≤ r1) hgb with ⟨u, hu1, hur, hbu_mod⟩
  -- Pick a huge scaling factor `K := 4 * w2 * N * r1` and two interior rational points `tL < tR` in `J(b)`:
  -- `D_base := K * b * m1 * N`
  -- `δ_L := K * m1 * s1 - 1` (just inside left edge `s1 / (b * r1 * N)`)
  -- `δ_R := K * b + 1` (just inside right edge `1 / (m1 * r1 * N)`)
  let K : Nat := 4 * w2 * N * r1
  have hK_pos : 0 < K :=
    Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by omega) (Nat.mul_pos (by omega) (by omega))) (by omega)) (by omega)
  let D_base : Nat := K * b * m1 * N
  have hDbase_pos : 0 < D_base :=
    Nat.mul_pos (Nat.mul_pos (Nat.mul_pos hK_pos hb_pos) (by omega)) (by omega)
  let tDen : Nat := D_base * r1
  have htDen_pos : 0 < tDen := Nat.mul_pos hDbase_pos (by omega)
  let δL : Nat := K * m1 * s1 - 1
  let δR : Nat := K * b + 1
  have hKm1s1_ge : 2 ≤ K * m1 * s1 := by
    have : 1 * 2 * 2 ≤ K * m1 * s1 := Nat.mul_le_mul (Nat.mul_le_mul hK_pos hm1) hs1_ge2; omega
  have hδR_lt_δL : δR < δL := by
    -- `K * b + 1 < K * m1 * s1 - 1` since `b + 1 ≤ m1 * s1` and `K ≥ 4`!
    have hK4 : 4 ≤ K := by
      have : 4 * 1 * 1 * 1 ≤ K :=
        Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.le_refl 4) (Nat.mul_pos (by omega) (by omega))) (by omega)) (by omega)
      omega
    have h1 : b + 1 ≤ m1 * s1 := by dsimp only [s1, N]; omega
    have h2 : K * (b + 1) ≤ K * (m1 * s1) := Nat.mul_le_mul_left K h1
    rw [Nat.mul_add, Nat.mul_one, ← Nat.mul_assoc] at h2
    dsimp only [δR, δL]; omega
  -- Helper: any `δ_raw` with `K * b < δ_raw < K * m1 * s1` gives `distLe w2 (u*D_base - δ_raw) tDen 1 N`!
  have hw2_hit : ∀ δ_raw : Nat, K * b < δ_raw → δ_raw < K * m1 * s1 →
      distLe w2 ((u : Int) * (D_base : Int) - (δ_raw : Int)) tDen 1 N := by
    intro δ_raw hlo hhi
    let tNum : Int := (u : Int) * (D_base : Int) - (δ_raw : Int)
    have hδ_eq : (u : Int) * (D_base : Int) - tNum = (δ_raw : Int) := by dsimp only [tNum]; omega
    have hδ_lo : (D_base : Int) < (m1 : Int) * (N : Int) * ((u : Int) * (D_base : Int) - tNum) := by
      rw [hδ_eq]
      have hnat : D_base < m1 * N * δ_raw := by
        have h1 := Nat.mul_lt_mul_of_pos_left hlo (Nat.mul_pos (by omega : 0 < m1) (by omega : 0 < N))
        have teq : m1 * N * (K * b) = D_base := by dsimp only [D_base]; ac_rfl
        omega
      have hcast := Int.ofNat_lt.mpr hnat
      rw [Int.natCast_mul, Int.natCast_mul] at hcast; exact hcast
    have hδ_hi : (b : Int) * (N : Int) * ((u : Int) * (D_base : Int) - tNum) < (s1 : Int) * (D_base : Int) := by
      rw [hδ_eq]
      have hnat : b * N * δ_raw < s1 * D_base := by
        have h1 := Nat.mul_lt_mul_of_pos_left hhi (Nat.mul_pos hb_pos (by omega : 0 < N))
        have teq : b * N * (K * m1 * s1) = s1 * D_base := by dsimp only [D_base]; ac_rfl
        omega
      have hcast := Int.ofNat_lt.mpr hnat
      rw [Int.natCast_mul, Int.natCast_mul, Int.natCast_mul] at hcast; exact hcast
    have hcore := gw_interval_retained_and_self hn (by omega : r1 ≤ n) h2r1 hm1 hm1_half
      hb_lo hb_hi hgb hu1 hur hbu_mod hDbase_pos hδ_lo hδ_hi
    rcases htight tNum tDen htDen_pos with ⟨v, hv, hle⟩
    rcases hv with ⟨hv1, hvn, hvr2, hnot_r1⟩ | rfl | ⟨p, hp, rfl⟩
    · have hvr1 : v ≠ r1 := hnot_r1 (r1, m1) (by simp)
      rcases hle with ⟨l, hl⟩
      have hgt := hcore.2 v hv1 hvn hvr1 l
      dsimp only [tDen] at hl
      omega
    · exact hle
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      rw [hp] at hle
      rcases hle with ⟨l, hl⟩
      have hgt := hcore.1 l
      dsimp only [tDen] at hl
      omega
  rcases hw2_hit δL (by omega) (by dsimp only [δL]; omega) with ⟨qL, hqL⟩
  rcases hw2_hit δR (by dsimp only [δR]; omega) (by omega) with ⟨qR, hqR⟩
  rw [Int.natCast_one, Int.one_mul] at hqL hqR
  -- Prove `qL = qR`: `w2 * (δL - δR) * N + 2 * tDen < N * tDen`!
  have hq_eq : qL = qR := by
    -- `|(qR - qL) * tDen| = |((w2 * tR - qR * tDen) - (w2 * tL - qL * tDen)) - w2 * (δL - δR)|`
    -- Multiply by `N`: `|qR - qL| * tDen * N ≤ 2 * tDen + w2 * (δL - δR) * N < tDen * N`!
    have hstep1 : iabs ((qR - qL) * (tDen : Int)) * (N : Int) ≤
        2 * (tDen : Int) + (w2 : Int) * ((δL - δR : Nat) : Int) * (N : Int) := by
      have hid : (qR - qL) * (tDen : Int) =
          ((w2 : Int) * ((u : Int) * (D_base : Int) - (δL : Int)) - qL * (tDen : Int)) -
          ((w2 : Int) * ((u : Int) * (D_base : Int) - (δR : Int)) - qR * (tDen : Int)) +
          (w2 : Int) * ((δL - δR : Nat) : Int) := by
        rw [Int.natCast_sub (by omega : δR ≤ δL), Int.sub_mul, Int.mul_sub, Int.mul_sub, Int.mul_sub]; omega
      have htri : iabs ((qR - qL) * (tDen : Int)) ≤
          iabs ((w2 : Int) * ((u : Int) * (D_base : Int) - (δL : Int)) - qL * (tDen : Int)) +
          iabs ((w2 : Int) * ((u : Int) * (D_base : Int) - (δR : Int)) - qR * (tDen : Int)) +
          (w2 : Int) * ((δL - δR : Nat) : Int) := by
        rw [hid]
        have ha1 := le_iabs ((w2 : Int) * ((u : Int) * (D_base : Int) - (δL : Int)) - qL * (tDen : Int))
        have ha2 := neg_le_iabs ((w2 : Int) * ((u : Int) * (D_base : Int) - (δL : Int)) - qL * (tDen : Int))
        have hb1 := le_iabs ((w2 : Int) * ((u : Int) * (D_base : Int) - (δR : Int)) - qR * (tDen : Int))
        have hb2 := neg_le_iabs ((w2 : Int) * ((u : Int) * (D_base : Int) - (δR : Int)) - qR * (tDen : Int))
        have hnn : 0 ≤ (w2 : Int) * ((δL - δR : Nat) : Int) := Int.mul_nonneg (by omega) (by omega)
        unfold iabs; split <;> omega
      have hm := Int.mul_le_mul_of_nonneg_right htri (by omega : (0 : Int) ≤ (N : Int))
      rw [Int.add_mul, Int.add_mul] at hm
      omega
    -- Show `2 * tDen + w2 * (δL - δR) * N < tDen * N` (since `w2 * (δL - δR) * N < (m2 / r1) * tDen * N < (1/2) * tDen * N` and `N ≥ 7`)!
    have hstep2 : 2 * (tDen : Int) + (w2 : Int) * ((δL - δR : Nat) : Int) * (N : Int) < (tDen : Int) * (N : Int) := by
      have hnat : 2 * tDen + w2 * (δL - δR) * N < tDen * N := by
        -- `w2 * (δL - δR) * N < m2 * r2 * (K * m1 * s1) * N ≤ m2 * N * (K * m1 * b) * N = m2 * N * D_base`
        -- And `2 * m2 < r1` (since `(m1 + m2) * s1 ≤ r1` and `s1 ≥ 2`) gives `2 * m2 * N * D_base < r1 * N * D_base = tDen * N`!
        -- Better: `4 * m2 < r1`? Wait: `s1 ≥ 2, m1 ≥ 2` → `(m1 + m2) * s1 ≥ 2 * m2 + 4`, so `2 * m2 + 4 ≤ r1`, and `N ≥ 7` → `2 * tDen + (1/2) * tDen * N < tDen * N`!
        have hδ_lt : δL - δR < K * m1 * s1 := by dsimp only [δL, δR]; omega
        have h1 : w2 * (δL - δR) * N < m2 * N * (K * m1 * b) * N := by
          have ha : w2 * (δL - δR) < w2 * (K * m1 * s1) := Nat.mul_lt_mul_of_pos_left hδ_lt (Nat.mul_pos (by omega) (by omega))
          have hb1 : m2 * r2 ≤ m2 * N := Nat.mul_le_mul_left m2 (by dsimp only [N]; omega)
          have hb2 : K * m1 * s1 ≤ K * m1 * b := Nat.mul_le_mul_left (K * m1) (by dsimp only [s1, N]; omega)
          have hprod : w2 * (K * m1 * s1) ≤ m2 * N * (K * m1 * b) := Nat.mul_le_mul hb1 hb2
          exact Nat.mul_lt_mul_of_pos_right (by omega) (by omega : 0 < N)
        have h2 : 2 * (m2 * N * (K * m1 * b) * N) ≤ tDen * N := by
          have h2m2 : 2 * m2 ≤ r1 := by
            have : (m1 + m2) * 2 ≤ (m1 + m2) * s1 := Nat.mul_le_mul_left _ hs1_ge2
            dsimp only [s1, N] at this; omega
          have hm := Nat.mul_le_mul_right (D_base * N) h2m2
          have tl : 2 * m2 * (D_base * N) = 2 * (m2 * N * (K * m1 * b) * N) := by dsimp only [D_base]; ac_rfl
          have tr : r1 * (D_base * N) = tDen * N := by dsimp only [tDen]; ac_rfl
          omega
        -- `2 * tDen * 2 = 4 * tDen < 3 * tDen`? No: `2 * (2 * tDen + w2*(δL - δR)*N) < 4 * tDen + tDen * N < 2 * tDen * N` since `N ≥ 7 > 4`!
        have h4 : 4 * tDen < tDen * N := by
          have := Nat.mul_lt_mul_of_pos_left (by dsimp only [N]; omega : 4 < N) htDen_pos
          rw [Nat.mul_comm tDen 4] at this; exact this
        omega
      have hcast := Int.ofNat_lt.mpr hnat
      rw [Int.natCast_add, Int.natCast_mul, Int.natCast_mul, Int.natCast_mul, Int.natCast_mul, cast2] at hcast
      exact hcast
    have hlt_abs : iabs (qR - qL) * ((tDen : Int) * (N : Int)) < 1 * ((tDen : Int) * (N : Int)) := by
      rw [iabs_mul, iabs_of_nonneg (by omega : (0 : Int) ≤ (tDen : Int)), Int.mul_assoc] at hstep1
      rw [Int.one_mul]; omega
    have hlt1 : iabs (qR - qL) < 1 := Int.lt_of_mul_lt_mul_right hlt_abs (Int.mul_nonneg (by omega) (by omega))
    unfold iabs at hlt1; split at hlt1 <;> omega
  rw [hq_eq] at hqL
  -- Now write `ρ : Int := (w2 * u : Int) - qR * r1` and extract the EXACT bounds on `ρ` from `hqL` and `hqR`!
  let ρ : Int := (w2 : Int) * (u : Int) - qR * (r1 : Int)
  -- Key identity: `w2 * (u * D_base - δ_raw) - qR * tDen = ρ * D_base - w2 * δ_raw`!
  have hid_ρ : ∀ δ_raw : Nat, (w2 : Int) * ((u : Int) * (D_base : Int) - (δ_raw : Int)) - qR * (tDen : Int) =
      ρ * (D_base : Int) - (w2 : Int) * (δ_raw : Int) := by
    intro δ_raw; dsimp only [ρ, tDen]
    rw [Int.natCast_mul D_base r1, Int.mul_sub, Int.sub_mul]
    have t1 : (w2 : Int) * ((u : Int) * (D_base : Int)) = (w2 : Int) * (u : Int) * (D_base : Int) := by ac_rfl
    have t2 : qR * ((D_base : Int) * (r1 : Int)) = qR * (r1 : Int) * (D_base : Int) := by ac_rfl
    rw [t1, t2]; omega
  rw [hid_ρ δL] at hqL
  rw [hid_ρ δR] at hqR
  -- From `hqL`: `-(ρ * D_base - w2 * δL) * N ≤ tDen`, i.e., `w2 * δL * N - tDen ≤ ρ * D_base * N`!
  have hρ_lo_raw : (w2 : Int) * (δL : Int) * (N : Int) - (tDen : Int) ≤ ρ * (D_base : Int) * (N : Int) := by
    have h1 := neg_le_iabs (ρ * (D_base : Int) - (w2 : Int) * (δL : Int))
    have h2 := Int.mul_le_mul_of_nonneg_right h1 (by omega : (0 : Int) ≤ (N : Int))
    rw [Int.neg_sub, Int.sub_mul] at h2; omega
  -- From `hqR`: `(ρ * D_base - w2 * δR) * N ≤ tDen`, i.e., `ρ * D_base * N ≤ tDen + w2 * δR * N`!
  have hρ_hi_raw : ρ * (D_base : Int) * (N : Int) ≤ (tDen : Int) + (w2 : Int) * (δR : Int) * (N : Int) := by
    have h1 := le_iabs (ρ * (D_base : Int) - (w2 : Int) * (δR : Int))
    have h2 := Int.mul_le_mul_of_nonneg_right h1 (by omega : (0 : Int) ≤ (N : Int))
    rw [Int.sub_mul] at h2; omega
  -- 1. Prove `0 ≤ ρ`: from `hρ_lo_raw`, `w2 * δL * N - tDen > -D_base * N`, so `ρ > -1`, hence `0 ≤ ρ`!
  have hρ_nonneg : 0 ≤ ρ := by
    have hgt : -((D_base : Int) * (N : Int)) < ρ * (D_base : Int) * (N : Int) := by
      have h1 : (tDen : Int) < (D_base : Int) * (N : Int) := by
        dsimp only [tDen]; rw [Int.natCast_mul]
        exact Int.mul_lt_mul_of_pos_left (by dsimp only [N]; omega : (r1 : Int) < (N : Int)) (by omega)
      have h2 : 0 ≤ (w2 : Int) * (δL : Int) * (N : Int) :=
        Int.mul_nonneg (Int.mul_nonneg (by omega) (by omega)) (by omega)
      omega
    have hgt' : (-1 : Int) * ((D_base : Int) * (N : Int)) < ρ * ((D_base : Int) * (N : Int)) := by
      rw [Int.neg_mul, Int.one_mul, ← Int.mul_assoc]; exact hgt
    have hlt := Int.lt_of_mul_lt_mul_right hgt' (Int.mul_nonneg (by omega) (by omega))
    omega
  -- 2. Prove `ρ * m1 < m1 + m2`!
  have hρ_ub : ρ * (m1 : Int) < (m1 : Int) + (m2 : Int) := by
    -- Multiply `hρ_hi_raw` by `m1`: `ρ * m1 * D_base * N ≤ m1 * tDen + w2 * m1 * δR * N`
    -- Show `m1 * tDen + w2 * m1 * δR * N < (m1 + m2) * D_base * N`!
    -- Indeed: `m1 * tDen = m1 * r1 * D_base = m1 * (N - s1) * D_base = m1 * D_base * N - m1 * s1 * D_base`,
    -- and `w2 * m1 * δR * N = m2 * r2 * m1 * (K*b + 1) * N = m2 * r2 * D_base + m2 * r2 * m1 * N`
    -- `= m2 * D_base * N - m2 * s2 * D_base + w2 * m1 * N`!
    -- Since `w2 * m1 * N < m1 * s1 * D_base` (as `D_base = 4*w2*N*r1 * b * m1 * N > w2 * N`), LHS < `(m1 + m2) * D_base * N`!
    have hlt_scaled : (ρ * (m1 : Int)) * ((D_base : Int) * (N : Int)) <
        ((m1 : Int) + (m2 : Int)) * ((D_base : Int) * (N : Int)) := by
      have hm := Int.mul_le_mul_of_nonneg_left hρ_hi_raw (by omega : (0 : Int) ≤ (m1 : Int))
      have hstrict : (m1 : Int) * ((tDen : Int) + (w2 : Int) * (δR : Int) * (N : Int)) <
          ((m1 : Int) + (m2 : Int)) * ((D_base : Int) * (N : Int)) := by
        have hnat : m1 * (tDen + w2 * δR * N) < (m1 + m2) * (D_base * N) := by
          have h1 : m1 * tDen + m1 * s1 * D_base = m1 * (D_base * N) := by
            have : r1 + s1 = N := by dsimp only [s1, N]; omega
            dsimp only [tDen]
            have : m1 * (D_base * r1) + m1 * s1 * D_base = m1 * D_base * (r1 + s1) := by
              rw [Nat.mul_add]; congr 1 <;> ac_rfl
            rw [this, show r1 + s1 = N by dsimp only [s1, N]; omega]; ac_rfl
          have h2 : m1 * (w2 * (K * b) * N) + m2 * s2 * D_base = m2 * (D_base * N) := by
            have hr2s2 : r2 + s2 = N := by dsimp only [s2, N]; omega
            have t1 : m1 * (w2 * (K * b) * N) = m2 * D_base * r2 := by dsimp only [w2, D_base]; ac_rfl
            have t2 : m2 * s2 * D_base = m2 * D_base * s2 := by ac_rfl
            rw [t1, t2, ← Nat.mul_add, hr2s2]; ac_rfl
          have h3 : m1 * (w2 * δR * N) = m1 * (w2 * (K * b) * N) + m1 * w2 * N := by
            dsimp only [δR]
            rw [Nat.mul_add w2 (K * b) 1, Nat.mul_one, Nat.add_mul, Nat.mul_add]
            congr 1; ac_rfl
          have h4 : m1 * w2 * N < m1 * s1 * D_base := by
            -- `D_base = 4 * w2 * N * r1 * b * m1 * N > w2 * N`!
            have hD_gt : w2 * N < s1 * D_base := by
              have hle : w2 * N ≤ K := by
                have h1' : 1 * (w2 * N) * 1 ≤ 4 * (w2 * N) * r1 :=
                  Nat.mul_le_mul (Nat.mul_le_mul (by omega) (Nat.le_refl _)) (by omega)
                dsimp only [K]
                have teq : 4 * (w2 * N) * r1 = 4 * w2 * N * r1 := by ac_rfl
                omega
              have hlt : K < s1 * D_base := by
                have hge2 : 2 ≤ s1 * (b * m1 * N) := by
                  have : 2 * 1 ≤ s1 * (b * m1 * N) :=
                    Nat.mul_le_mul hs1_ge2 (Nat.mul_pos (Nat.mul_pos hb_pos (by omega)) (by omega))
                  omega
                have := Nat.mul_lt_mul_of_pos_left (by omega : 1 < s1 * (b * m1 * N)) hK_pos
                rw [Nat.mul_one] at this
                have teq : K * (s1 * (b * m1 * N)) = s1 * D_base := by dsimp only [D_base]; ac_rfl
                omega
              omega
            have := Nat.mul_lt_mul_of_pos_left hD_gt (by omega : 0 < m1)
            have tl : m1 * (w2 * N) = m1 * w2 * N := by ac_rfl
            have tr : m1 * (s1 * D_base) = m1 * s1 * D_base := by ac_rfl
            omega
          rw [Nat.mul_add, Nat.add_mul, h3]
          omega
        have hcast := Int.ofNat_lt.mpr hnat
        rw [Int.natCast_mul, Int.natCast_add, Int.natCast_mul, Int.natCast_mul,
            Int.natCast_add, Int.natCast_mul, Int.natCast_mul] at hcast
        exact hcast
      have t1 : (ρ * (m1 : Int)) * ((D_base : Int) * (N : Int)) = (m1 : Int) * (ρ * (D_base : Int) * (N : Int)) := by ac_rfl
      omega
    exact Int.lt_of_mul_lt_mul_right hlt_scaled (Int.mul_nonneg (by omega) (by omega))
  -- Convert `ρ ≥ 0` to a Nat `ρN`!
  let ρN : Nat := ρ.toNat
  have hρN_eq : (ρN : Int) = ρ := Int.toNat_of_nonneg hρ_nonneg
  have hρN_ub : ρN * m1 < m1 + m2 := by
    have : ((ρN * m1 : Nat) : Int) < ((m1 + m2 : Nat) : Int) := by
      rw [Int.natCast_mul, Int.natCast_add, hρN_eq]; exact hρ_ub
    exact Int.ofNat_lt.mp this
  -- 3. Prove `ρN ≥ 1` (since `m2 * Δ < r1` and `b * ρN ≡ m2 * Δ (mod r1)`, if `ρN = 0` then `r1 ∣ m2 * Δ`, impossible)!
  -- First establish `b * ρN ≡ m2 * Δ (mod r1)`!
  have hm2Δ_lt_r1 : m2 * Δ < r1 := by
    have h1 : Δ < s1 := by dsimp only [Δ, s1, N]; omega
    have h2 : m2 * Δ < m2 * s1 := Nat.mul_lt_mul_of_pos_left h1 (by omega)
    have h3 : m2 * s1 ≤ (m1 + m2) * s1 := Nat.mul_le_mul_right s1 (by omega)
    dsimp only [s1, N] at h2 h3 ⊢; omega
  have hbρ_lt_r1 : b * ρN < r1 := by
    -- `b * ρN * m1 < (m1 * s1) * (m1 + m2)` → `b * ρN < (m1 + m2) * s1 ≤ r1`!
    have h1 : b * (ρN * m1) < (m1 * s1) * (m1 + m2) := by
      have ha : b < m1 * s1 := hb_hi
      have hb' : ρN * m1 < m1 + m2 := hρN_ub
      have h1' : b * (ρN * m1) < b * (m1 + m2) := Nat.mul_lt_mul_of_pos_left hb' hb_pos
      have h2' : b * (m1 + m2) ≤ (m1 * s1) * (m1 + m2) := Nat.mul_le_mul_right _ (by omega)
      omega
    have h2 : m1 * (b * ρN) < m1 * ((m1 + m2) * s1) := by
      have tl : m1 * (b * ρN) = b * (ρN * m1) := by ac_rfl
      have tr : m1 * ((m1 + m2) * s1) = (m1 * s1) * (m1 + m2) := by ac_rfl
      omega
    have h3 : b * ρN < (m1 + m2) * s1 := Nat.lt_of_mul_lt_mul_left h2
    dsimp only [s1, N] at h3; omega
  -- Exact equality `b * ρN = m2 * Δ`!
  have hbρ_eq : b * ρN = m2 * Δ := by
    -- `w2 * u = qR * r1 + ρN`, and `w2 = m2 * (r1 + Δ)`, so `m2 * Δ * u ≡ ρN (mod r1)`.
    -- Multiply by `b`: `m2 * Δ * (b * u) ≡ b * ρN (mod r1)`, i.e. `m2 * Δ ≡ b * ρN (mod r1)`!
    have hmod_u : (m2 * Δ * u) % r1 = ρN % r1 := by
      have hnat_eq : (w2 : Int) * (u : Int) = qR * (r1 : Int) + (ρN : Int) := by
        rw [hρN_eq]; dsimp only [ρ]; omega
      have hqR_nn : 0 ≤ qR := by
        apply Classical.byContradiction; intro hneg
        have : qR * (r1 : Int) ≤ -(r1 : Int) := by
          have := Int.mul_le_mul_of_nonneg_right (show qR ≤ -1 by omega) (by omega : (0 : Int) ≤ (r1 : Int))
          omega
        have hρ_lt_r1 : ρN < r1 := by
          have : 1 * ρN ≤ b * ρN := Nat.mul_le_mul_right ρN hb_pos; omega
        have hwu_nn : 0 ≤ (w2 : Int) * (u : Int) := Int.mul_nonneg (by omega) (by omega)
        omega
      let qRN : Nat := qR.toNat
      have hqRN : (qRN : Int) = qR := Int.toNat_of_nonneg hqR_nn
      have hwu_nat : w2 * u = qRN * r1 + ρN := by
        have hcast : ((w2 * u : Nat) : Int) = ((qRN * r1 + ρN : Nat) : Int) := by
          rw [Int.natCast_mul w2 u, Int.natCast_add, Int.natCast_mul qRN r1, hqRN]; exact hnat_eq
        exact Int.ofNat.inj hcast
      have hw2_split : w2 * u = (m2 * u) * r1 + m2 * Δ * u := by
        dsimp only [w2]
        have hr2_eq : r2 = r1 + Δ := by dsimp only [Δ]; omega
        rw [hr2_eq, Nat.mul_add, Nat.add_mul]
        congr 1; ac_rfl
      have h1 : (w2 * u) % r1 = ρN % r1 := by
        rw [hwu_nat, Nat.add_mod, Nat.mul_mod_left, Nat.zero_add, Nat.mod_mod]
      have h2 : (w2 * u) % r1 = (m2 * Δ * u) % r1 := by
        rw [hw2_split, Nat.add_mod, Nat.mul_mod_left, Nat.zero_add, Nat.mod_mod]
      omega
    have hmod_eq : (b * ρN) % r1 = (m2 * Δ) % r1 := by
      have h1 : (b * ρN) % r1 = (b * (m2 * Δ * u)) % r1 := by
        rw [Nat.mul_mod b ρN, ← hmod_u, ← Nat.mul_mod]
      have h2 : b * (m2 * Δ * u) = (m2 * Δ) * (b * u) := by ac_rfl
      rw [h1, h2, Nat.mul_mod, hbu_mod, Nat.mul_one, Nat.mod_mod]
    rw [Nat.mod_eq_of_lt hbρ_lt_r1, Nat.mod_eq_of_lt hm2Δ_lt_r1] at hmod_eq
    exact hmod_eq
  -- 4. Finally prove `m2 * s2 ≤ b` from `hρ_lo_raw` and `thm5_cancellation_identity`!
  have hb_ge_m2s2 : m2 * s2 ≤ b := by
    -- Multiply `hρ_lo_raw` by `b`: `b * w2 * δL * N - b * tDen ≤ (b * ρN) * D_base * N = m2 * Δ * D_base * N`!
    -- Substitute `δL = K * m1 * s1 - 1` and `r2 * s1 = Δ * N + s2 * r1`:
    -- `b * w2 * (K*m1*s1) * N = m2 * (r2 * s1) * D_base = m2 * Δ * D_base * N + m2 * s2 * r1 * D_base`!
    -- So `m2 * s2 * tDen - b * w2 * N - b * tDen ≤ 0`, i.e., `m2 * s2 * tDen ≤ b * tDen + b * w2 * N`!
    -- Since `b * w2 * N < tDen` (as `K = 4 * w2 * N * r1` and `tDen = K * b * m1 * N * r1`), `m2 * s2 * tDen < (b + 1) * tDen`, so `m2 * s2 ≤ b`!!
    have hmul_b := Int.mul_le_mul_of_nonneg_left hρ_lo_raw (by omega : (0 : Int) ≤ (b : Int))
    have hbr_eq : (b : Int) * (ρ * (D_base : Int) * (N : Int)) = ((m2 * Δ * D_base * N : Nat) : Int) := by
      rw [← hρN_eq]
      have hcast : ((b * ρN * D_base * N : Nat) : Int) = ((m2 * Δ * D_base * N : Nat) : Int) := by rw [hbρ_eq]
      rw [Int.natCast_mul, Int.natCast_mul, Int.natCast_mul] at hcast
      have t1 : (b : Int) * ((ρN : Int) * (D_base : Int) * (N : Int)) =
          (b : Int) * (ρN : Int) * (D_base : Int) * (N : Int) := by ac_rfl
      omega
    rw [hbr_eq, Int.mul_sub] at hmul_b
    have hnat_ineq : b * w2 * δL * N ≤ b * tDen + m2 * Δ * D_base * N := by
      have hcast : ((b * w2 * δL * N : Nat) : Int) ≤ ((b * tDen + m2 * Δ * D_base * N : Nat) : Int) := by
        rw [Int.natCast_add, Int.natCast_mul (b * w2 * δL) N, Int.natCast_mul (b * w2) δL,
            Int.natCast_mul b w2, Int.natCast_mul b tDen]
        have t1 : (b : Int) * ((w2 : Int) * (δL : Int) * (N : Int)) =
            (b : Int) * (w2 : Int) * (δL : Int) * (N : Int) := by ac_rfl
        omega
      exact Int.ofNat_le.mp hcast
    -- Rewrite `b * w2 * (K * m1 * s1) * N = m2 * Δ * D_base * N + m2 * s2 * tDen` via `thm5_cancellation_identity`!
    have hcancel := thm5_cancellation_identity (show r1 + s1 = N by dsimp only [s1, N]; omega)
      (show r2 + s2 = N by dsimp only [s2, N]; omega) (show r1 + Δ = r2 by dsimp only [Δ]; omega)
    have hbig_eq : b * w2 * (K * m1 * s1) * N = m2 * Δ * D_base * N + m2 * s2 * tDen := by
      have h1 : b * w2 * (K * m1 * s1) * N = m2 * (r2 * s1) * D_base := by
        dsimp only [w2, D_base]; ac_rfl
      rw [h1, hcancel, Nat.mul_add, Nat.add_mul]
      congr 1
      · ac_rfl
      · dsimp only [tDen]; ac_rfl
    have hδL_eq : b * w2 * δL * N + b * w2 * N = b * w2 * (K * m1 * s1) * N := by
      dsimp only [δL]
      have h1 : (K * m1 * s1 - 1) + 1 = K * m1 * s1 := by omega
      calc b * w2 * (K * m1 * s1 - 1) * N + b * w2 * N
          = b * w2 * N * (K * m1 * s1 - 1) + b * w2 * N * 1 := by rw [Nat.mul_one]; congr 1; ac_rfl
        _ = b * w2 * N * ((K * m1 * s1 - 1) + 1) := (Nat.mul_add _ _ _).symm
        _ = b * w2 * (K * m1 * s1) * N := by rw [h1]; ac_rfl
    have htiny : b * w2 * N < tDen := by
      -- `tDen = 4 * w2 * N * r1 * b * m1 * N * r1 > b * w2 * N`!
      have h1 : 1 < 4 * r1 * m1 * N * r1 := by
        have : 4 * 1 * 1 * 1 * 1 ≤ 4 * r1 * m1 * N * r1 :=
          Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.le_refl 4) hr1) (by omega)) (by omega)) hr1
        omega
      have hw2_pos : 0 < w2 := Nat.mul_pos (by omega) (by omega)
      have h2 := Nat.mul_lt_mul_of_pos_left h1 (Nat.mul_pos (Nat.mul_pos hb_pos hw2_pos) (by omega : 0 < N))
      rw [Nat.mul_one] at h2
      have teq : b * w2 * N * (4 * r1 * m1 * N * r1) = tDen := by dsimp only [tDen, D_base, K]; ac_rfl
      omega
    have hlt_tDen : m2 * s2 * tDen < (b + 1) * tDen := by
      rw [Nat.add_mul, Nat.one_mul]; omega
    have hlt_b1 : m2 * s2 < b + 1 := Nat.lt_of_mul_lt_mul_right hlt_tDen
    omega
  refine ⟨hb_ge_m2s2, ⟨ρN, hbρ_eq.symm⟩, ?_⟩
  rw [← hbρ_eq]
  have h1 : b * (ρN * m1) < b * (m1 + m2) := Nat.mul_lt_mul_of_pos_left hρN_ub hb_pos
  have teq : b * ρN * m1 = b * (ρN * m1) := Nat.mul_assoc _ _ _
  omega

/-- Theorem 5 (Step 3 — Dyadic Smooth-Exclusion Corollary):
    Under the top-end window hypotheses, NO integer `x ∈ [s1, 2 * s1 - 1]` with `gcd(x, r1) = 1`
    and `gcd(x, Δ) = 1` can exist (when `2 ≤ s2`). -/
theorem thm5_no_coprime_in_dyadic {n r1 r2 m1 m2 x : Nat}
    (hn : 6 ≤ n) (hr1 : 1 ≤ r1) (hr12 : r1 < r2) (hr2 : r2 ≤ n)
    (hm1 : 2 ≤ m1) (hm2 : 2 ≤ m2) (hs2 : 2 ≤ n + 1 - r2)
    (hwin2 : (m1 + m2) * (n + 1 - r1) ≤ r1)
    (htight : ∀ (tNum : Int) (tDen : Nat), 0 < tDen →
      ∃ v, inV4 n r2 m2 [(r1, m1)] v ∧ distLe v tNum tDen 1 (n + 1))
    (hx_lo : n + 1 - r1 ≤ x) (hx_hi : x < 2 * (n + 1 - r1))
    (hgx_r1 : Nat.gcd x r1 = 1) (hgx_Δ : Nat.gcd x (r2 - r1) = 1) : False := by
  have hx_m1 : x < m1 * (n + 1 - r1) := by
    have := Nat.mul_le_mul_right (n + 1 - r1) hm1; omega
  have hcon := thm5_b1_constraints hn hr1 hr12 hr2 hm1 hm2 hwin2 htight hx_lo hx_m1 hgx_r1
  have hx_div_m2 : x ∣ m2 := Nat.Coprime.dvd_of_dvd_mul_right hgx_Δ hcon.2.1
  have hx_le_m2 : x ≤ m2 := Nat.le_of_dvd (by omega) hx_div_m2
  have h2m2 : 2 * m2 ≤ m2 * (n + 1 - r2) := by
    have := Nat.mul_le_mul_left m2 hs2; rw [Nat.mul_comm m2 2] at this; exact this
  omega

/-- Theorem 5 (Case I `p0`-Margin Inequalities, including `p0 ≥ 11` primorial bound `P* ≥ max(15*p0, p0^2)`):
    For `s2 ≥ 2, m2 ≥ 51`, `B = m2 * s2 - 1`, and `A = max((m2 + 1) / (2 * P*) + 1, p0)`,
    we have `3 * (p0 * A) ≤ 2 * B` in ALL four cases (`p0 = 3`, `p0 = 5`, `p0 = 7`, `p0 ≥ 11`). -/
theorem thm5_case1_p0_margins {m2 s2 p0 Pstar : Nat}
    (hm2 : 51 ≤ m2) (hs2 : 2 ≤ s2)
    (hcases :
      (p0 = 3 ∧ Pstar = 2) ∨
      (p0 = 5 ∧ Pstar = 6) ∨
      (p0 = 7 ∧ Pstar = 30 ∧ 60 ≤ m2 + 1) ∨
      (11 ≤ p0 ∧ 15 * p0 ≤ Pstar ∧ p0 * p0 ≤ Pstar ∧ 2 * Pstar ≤ m2 + 1)) :
    let B := m2 * s2 - 1
    let A := max ((m2 + 1) / (2 * Pstar) + 1) p0
    3 * (p0 * A) ≤ 2 * B := by
  have hB_ge : 2 * m2 - 1 ≤ m2 * s2 - 1 := by
    have : m2 * 2 ≤ m2 * s2 := Nat.mul_le_mul_left m2 hs2
    rw [Nat.mul_comm m2 2] at this; omega
  rcases hcases with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl, hm60⟩ | ⟨hp11, hP15, hPsq, hm2P⟩
  · -- `p0 = 3, Pstar = 2`
    dsimp only
    have h1 : 3 * (3 * ((m2 + 1) / 4 + 1)) ≤ 2 * (2 * m2 - 1) := by omega
    have h2 : 3 * (3 * 3) ≤ 2 * (2 * m2 - 1) := by omega
    by_cases h : (m2 + 1) / 4 + 1 ≤ 3
    · rw [Nat.max_eq_right h]; omega
    · rw [Nat.max_eq_left (by omega)]; omega
  · -- `p0 = 5, Pstar = 6`
    dsimp only
    have h1 : 3 * (5 * ((m2 + 1) / 12 + 1)) ≤ 2 * (2 * m2 - 1) := by omega
    have h2 : 3 * (5 * 5) ≤ 2 * (2 * m2 - 1) := by omega
    by_cases h : (m2 + 1) / 12 + 1 ≤ 5
    · rw [Nat.max_eq_right h]; omega
    · rw [Nat.max_eq_left (by omega)]; omega
  · -- `p0 = 7, Pstar = 30, 60 ≤ m2 + 1`
    dsimp only
    have h1 : 3 * (7 * ((m2 + 1) / 60 + 1)) ≤ 2 * (2 * m2 - 1) := by omega
    have h2 : 3 * (7 * 7) ≤ 2 * (2 * m2 - 1) := by omega
    by_cases h : (m2 + 1) / 60 + 1 ≤ 7
    · rw [Nat.max_eq_right h]; omega
    · rw [Nat.max_eq_left (by omega)]; omega
  · -- `p0 ≥ 11, Pstar ≥ max(15 * p0, p0^2), 2 * Pstar ≤ m2 + 1`
    dsimp only
    have hpart1 : 3 * (p0 * ((m2 + 1) / (2 * Pstar) + 1)) ≤ 2 * (2 * m2 - 1) := by
      have hdiv_le : 2 * Pstar * ((m2 + 1) / (2 * Pstar)) ≤ m2 + 1 := Nat.mul_div_le (m2 + 1) (2 * Pstar)
      have h30 : 30 * (p0 * ((m2 + 1) / (2 * Pstar))) ≤ m2 + 1 := by
        have h1 : 30 * p0 ≤ 2 * Pstar := by omega
        have h2 := Nat.mul_le_mul_right ((m2 + 1) / (2 * Pstar)) h1
        have teq : 30 * p0 * ((m2 + 1) / (2 * Pstar)) = 30 * (p0 * ((m2 + 1) / (2 * Pstar))) := by ac_rfl
        omega
      have hp0_le : 30 * p0 ≤ m2 + 1 := by omega
      rw [Nat.mul_add, Nat.mul_one, Nat.mul_add]
      omega
    have hpart2 : 3 * (p0 * p0) ≤ 2 * (2 * m2 - 1) := by omega
    by_cases h : (m2 + 1) / (2 * Pstar) + 1 ≤ p0
    · rw [Nat.max_eq_right h]; omega
    · rw [Nat.max_eq_left (by omega)]; omega

/-- Theorem 6 (Step 1): Every Goddyn-Wong pair `(r, m)` with `m ≥ 2` and `r < N` satisfies `s = N - r ≥ 2`. -/
theorem thm6_gw_s_ge_2 {N r m : Nat} (hm : 2 ≤ m) (hrN : r < N) (hgw : satisfiesGW N r m) :
    2 ≤ N - r := by
  apply Classical.byContradiction
  intro hle
  have hs1 : N - r = 1 := by omega
  have h1 := hgw 1 (by omega) (by rw [hs1]; omega)
  rw [Nat.gcd_one_left] at h1
  omega

/-- Theorem 6 (Step 2): At `n = 6` (`N = 7`), no accelerated runner `(r, m)` with `r > 3, m ≥ 2`
    satisfies the Goddyn-Wong criterion (`T_gw(6) = ∅`). -/
theorem thm6_n6_gw_empty {r m : Nat} (hr4 : 4 ≤ r) (hr6 : r ≤ 6) (hm2 : 2 ≤ m) :
    ¬ satisfiesGW 7 r m := by
  intro hgw
  have hs2 : 2 ≤ 7 - r := thm6_gw_s_ge_2 hm2 (by omega) hgw
  have hr_cases : r = 4 ∨ r = 5 := by omega
  rcases hr_cases with rfl | rfl
  · -- `r = 4, s = 3`: `b = 3 ∈ [3, 3*m - 1]` has `gcd(3, 4) = 1`!
    have h3 := hgw 3 (by omega) (by omega)
    exact absurd h3 (by decide)
  · -- `r = 5, s = 2`: `b = 2 ∈ [2, 2*m - 1]` has `gcd(2, 5) = 1`!
    have h2 := hgw 2 (by omega) (by omega)
    exact absurd h2 (by decide)

/-- Theorem 6 (Step 3 — Rosser-Schoenfeld Explicit & Asymptotic Margin Lemmas):
    Exact integer-scaled verifications of all Rosser-Schoenfeld (1962) Theorem 9/10 and PNT margins:
    1. `ms - 1 ≥ 101`, `s ≤ m`, `m ≥ 2` ⇒ `0.84 * (m * s - 1) > m`;
    2. `ms - 1 ≥ 101`, `s > m`, `m ≥ 3` ⇒ `0.84 * (m * s - 1) - 1.01624 * (s - 1) > m`;
    3. `ms - 1 ≥ 101`, `s > m`, `m = 2` ⇒ `0.84 * (2 * s - 1) - 1.01624 * (s - 1) > 2`;
    4. Uniform-`s` asymptotic branch: `s ≥ 3, m ≥ 5` ⇒ `0.95 * (m * s - 1) - 1.05 * (s - 1) > 2 * m`. -/
theorem thm6_rs_margins {m s : Nat} (_hm : 2 ≤ m) (hs : 2 ≤ s) :
    (101 ≤ m * s - 1 → s ≤ m → 100000 * m < 84000 * (m * s - 1)) ∧
    (101 ≤ m * s - 1 → m < s → 3 ≤ m → 100000 * m + 101624 * (s - 1) < 84000 * (m * s - 1)) ∧
    (101 ≤ m * s - 1 → m < s → m = 2 → 100000 * m + 101624 * (s - 1) < 84000 * (m * s - 1)) ∧
    (3 ≤ s → 5 ≤ m → 200 * m + 105 * (s - 1) < 95 * (m * s - 1)) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro h101 hsm
    have h2m : 2 * m ≤ m * s := by have := Nat.mul_le_mul_left m hs; rw [Nat.mul_comm m 2] at this; exact this
    omega
  · intro h101 hms hm3
    -- `84000 * (m * s - 1) - 101624 * (s - 1) = (84000 * m - 101624) * s + 17624`
    -- For `m ≥ 3`, `84000 * m - 101624 ≥ 50100 * m` and `s ≥ 4` gives `50100 * m * 4 = 200400 * m > 100000 * m`!
    have hs4 : 4 ≤ s := by omega
    have hcoeff : 50100 * m ≤ 84000 * m - 101624 := by omega
    have hmul : 50100 * m * 4 ≤ (84000 * m - 101624) * s := Nat.mul_le_mul hcoeff hs4
    have hsub_eq : (84000 * m - 101624) * s + 101624 * s = 84000 * (m * s) := by
      have h1 : 101624 ≤ 84000 * m := by omega
      have h2 := Nat.sub_mul (84000 * m) 101624 s
      have h3 : 101624 * s ≤ 84000 * m * s := Nat.mul_le_mul_right s h1
      have h4 : 84000 * m * s = 84000 * (m * s) := Nat.mul_assoc _ _ _
      omega
    have hms_pos : 1 ≤ m * s := Nat.mul_pos (by omega) (by omega)
    have h1 : 84000 * (m * s - 1) + 84000 = 84000 * (m * s) := by
      have := Nat.mul_sub 84000 (m * s) 1; rw [Nat.mul_one] at this; omega
    have h2 : 101624 * (s - 1) + 101624 = 101624 * s := by
      have := Nat.mul_sub 101624 s 1; rw [Nat.mul_one] at this; omega
    omega
  · intro h101 hms hm2
    rw [hm2] at h101 ⊢
    omega
  · intro hs3 hm5
    have h1 : 105 * (s - 1) + 105 = 105 * s := by
      have := Nat.mul_sub 105 s 1; rw [Nat.mul_one] at this; omega
    have h2 : 95 * (m * s - 1) + 95 = 95 * (m * s) := by
      have hms_pos : 1 ≤ m * s := Nat.mul_pos (by omega) (by omega)
      have := Nat.mul_sub 95 (m * s) 1; rw [Nat.mul_one] at this; omega
    have h3 : 285 * m ≤ 95 * (m * s) := by
      have := Nat.mul_le_mul_left m hs3
      have := Nat.mul_le_mul_left 95 this
      have teq : 95 * (m * 3) = 285 * m := by ac_rfl
      omega
    -- `(95 * m - 105) * s ≥ (95 * m - 105) * 3 = 285 * m - 315`, and for `m ≥ 5`, `285*m - 315 > 200*m`!
    have hcoeff : 105 ≤ 95 * m := by omega
    have hsub_eq : (95 * m - 105) * s + 105 * s = 95 * (m * s) := by
      have := Nat.sub_mul (95 * m) 105 s
      have hle : 105 * s ≤ 95 * m * s := Nat.mul_le_mul_right s hcoeff
      have hassoc : 95 * m * s = 95 * (m * s) := Nat.mul_assoc _ _ _
      omega
    have hmul : (95 * m - 105) * 3 ≤ (95 * m - 105) * s := Nat.mul_le_mul_left _ hs3
    omega

/-- Theorem 6 (Step 4 — Primorial Tight Ridge Corollary from Theorem 1):
    For every even `P ≥ 6` whose smallest coprime `c1(P) = q ≥ 5` is odd, setting `n = P + 1` and `m = (q - 1) / 2`
    yields a TIGHT single-speed modification `V_{n,m}` (`ML = 1 / (n + 1)`) with `max V = m * P`. -/
theorem thm6_primorial_tight_cor {P q : Nat} (hP : 6 ≤ P) (hq5 : 5 ≤ q) (hq_odd : q % 2 = 1)
    (hc : isFirstUnit P q) :
    let n := P + 1
    let k := (q - 1) / 2
    (∀ v, inV1 n k v → distGe v 1 (n + 1) 1 (n + 1)) ∧
    (∀ (tNum : Int) (tDen : Nat), 0 < tDen → ∃ v, inV1 n k v ∧ distLe v tNum tDen 1 (n + 1)) := by
  have hk2 : 2 ≤ (q - 1) / 2 := by omega
  have h2k_lt : 2 * ((q - 1) / 2) < q := by omega
  have hsub : P + 1 - 1 = P := by omega
  have hc' : isFirstUnit (P + 1 - 1) q := by rw [hsub]; exact hc
  refine ⟨thm1_lower_tight (n := P + 1) (k := (q - 1) / 2) (c := q) (by omega) hc' hk2 (Nat.le_of_lt h2k_lt), ?_⟩
  intro tNum tDen hb
  have hup := thm1_upper (n := P + 1) (k := (q - 1) / 2) (c := q) (tNum := tNum) (by omega) hc' hk2
    (by omega : (q - 1) / 2 < q) hb
  simp only [show 2 * ((q - 1) / 2) ≤ q from Nat.le_of_lt h2k_lt, ↓reduceIte] at hup
  exact hup

/-- Concrete Kernel Witness 1 (Theorem 1 exact `u*` at `n = 5, k = 2`):
    `V_{5,2} = {1, 2, 3, 5, 8}` attains `distGe v 32 44 2 11` (at `t* = (3*11 - 1)/44 = 8/11`, `u* = 3`),
    whereas the naive residue `u = 1` (`t = (1*11 - 1)/44 = 10/44`) fails at `v = 4` (`‖40/44‖ = 1/11 < 2/11`). -/
theorem thm1_n5_u3_witness :
    (∀ v, inV1 5 2 v → distGe v 32 44 2 11) ∧ ¬ distGe 4 10 44 2 11 := by
  constructor
  · have hc : isFirstUnit 4 3 := by
      refine ⟨by omega, by decide, ?_⟩
      intro v hv1 hv2
      have : v = 2 := by omega
      rw [this]; decide
    exact (thm1_lower_blr (n := 5) (k := 2) (c := 3) (u := 3)
      (by omega) hc (by omega) (by omega) (by decide)).1
  · intro h
    have h1 := h 1
    exact absurd h1 (by decide)

/-- Concrete Kernel Witness 2 (Theorem 6 sole exception `(s, m) = (2, 2)` at `n = 7, w = 12`):
    Using `e < 272 / 100`, we certify `e^{12} < 7^7` (so `12 / (7 * ln 7) < 1`) via exact kernel arithmetic. -/
theorem thm6_n7_w12_lt_one : (272 : Nat) ^ 12 < 7 ^ 7 * 100 ^ 12 := by decide

/-- Concrete Kernel Witness 3 (Theorem 6 global maximum `(n, r, w) = (211, 210, 1050)`):
    Using `e < 272 / 100`, we certify `e^5 < 211` and hence for EVERY `k ≥ 1` (in particular `k = 210`,
    giving `e^{1050} < 211^{211}` and `1050 / (211 * ln 211) < 1`), `(272^5)^k < 211^(k+1) * (100^5)^k`. -/
theorem thm6_peak_n211_lt_one :
    (272 : Nat) ^ 5 < 211 * 100 ^ 5 ∧
    ∀ k : Nat, 1 ≤ k → ((272 : Nat) ^ 5) ^ k < 211 ^ (k + 1) * ((100 : Nat) ^ 5) ^ k := by
  have h5 : (272 : Nat) ^ 5 < 211 * 100 ^ 5 := by decide
  refine ⟨h5, ?_⟩
  intro k hk
  have hk_le : ((272 : Nat) ^ 5) ^ k ≤ (211 * 100 ^ 5) ^ k := Nat.pow_le_pow_left (Nat.le_of_lt h5) k
  rw [Nat.mul_pow] at hk_le
  have hpow : 211 ^ k < 211 ^ (k + 1) := by
    rw [Nat.pow_succ]
    have hpos : 0 < 211 ^ k := Nat.pow_pos (by omega)
    omega
  have hlt := Nat.mul_lt_mul_of_pos_right hpow (Nat.pow_pos (by omega) : 0 < ((100 : Nat) ^ 5) ^ k)
  omega

end PrimorialBarelyLonely
