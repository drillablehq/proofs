/-
  PRF-006: Exact Non-Binary Code Upper Bounds via Monomial-Averaged F_q-Subspace
  Coset-Collision Inequalities and Krawtchouk Positivity

  Self-contained `Init`-only Lean 4.34.0 kernel proof (0 Mathlib imports,
  0 `sorry`, 0 `admit`, 0 `native_decide`, 0 custom axioms, 0 warnings).

  Proves from first principles for ANY arbitrary (linear or nonlinear)
  quaternary code `C : List (Fin 6 → F4)` with `C.Nodup` and minimum
  Hamming distance at least 3:
    1. `delsarte_lp_a4_6_3_le_179` : `C.length ≤ 179` (exact Delsarte LP ceiling `896/5`)
    2. `a4_6_3_le_173`             : `C.length ≤ 173` (4-line Krawtchouk + coordinate-triple bound)
    3. `a4_6_3_le_172`             : `C.length ≤ 172` (general F_4-subspace Farkas certificate
                                                       using `COORD_s=3`, `R3+R3`, `R6`, `P3`)
-/

namespace QarySubspaceBounds

/-! ## Section 1: Finite Field F_4 and Trace Character χ_4 -/

inductive F4 : Type where
  | zero  : F4
  | one   : F4
  | two   : F4
  | three : F4
  deriving DecidableEq, Repr

namespace F4

def all : List F4 := [.zero, .one, .two, .three]
def nonzero : List F4 := [.one, .two, .three]

def add : F4 → F4 → F4
  | .zero,  y      => y
  | x,      .zero  => x
  | .one,   .one   => .zero
  | .one,   .two   => .three
  | .one,   .three => .two
  | .two,   .one   => .three
  | .two,   .two   => .zero
  | .two,   .three => .one
  | .three, .one   => .two
  | .three, .two   => .one
  | .three, .three => .zero

def mul : F4 → F4 → F4
  | .zero,  _      => .zero
  | _,      .zero  => .zero
  | .one,   y      => y
  | x,      .one   => x
  | .two,   .two   => .three
  | .two,   .three => .one
  | .three, .two   => .one
  | .three, .three => .two

def tr : F4 → Bool
  | .zero  => false
  | .one   => false
  | .two   => true
  | .three => true

def chi (a b : F4) : Int :=
  if tr (mul a b) then -1 else 1

def nz (x : F4) : Bool :=
  match x with
  | .zero => false
  | _     => true

theorem nz_zero : nz .zero = false := rfl
theorem nz_one : nz .one = true := rfl
theorem nz_two : nz .two = true := rfl
theorem nz_three : nz .three = true := rfl

theorem mem_all (x : F4) : x ∈ all := by
  cases x <;> decide

theorem nodup_all : all.Nodup := by decide

theorem add_comm (x y : F4) : add x y = add y x := by
  cases x <;> cases y <;> rfl

theorem add_assoc (x y z : F4) : add (add x y) z = add x (add y z) := by
  cases x <;> cases y <;> cases z <;> rfl

theorem add_zero (x : F4) : add x .zero = x := by
  cases x <;> rfl

theorem zero_add (x : F4) : add .zero x = x := by
  cases x <;> rfl

theorem add_self (x : F4) : add x x = .zero := by
  cases x <;> rfl

theorem add_eq_zero_iff (x y : F4) : add x y = .zero ↔ x = y := by
  cases x <;> cases y <;> decide

theorem nz_add_eq (x y : F4) : nz (add x y) = (x != y) := by
  cases x <;> cases y <;> rfl

theorem mul_comm (x y : F4) : mul x y = mul y x := by
  cases x <;> cases y <;> rfl

theorem mul_assoc (x y z : F4) : mul (mul x y) z = mul x (mul y z) := by
  cases x <;> cases y <;> cases z <;> rfl

theorem mul_zero (x : F4) : mul x .zero = .zero := by
  cases x <;> rfl

theorem zero_mul (x : F4) : mul .zero x = .zero := by
  cases x <;> rfl

theorem mul_one (x : F4) : mul x .one = x := by
  cases x <;> rfl

theorem one_mul (x : F4) : mul .one x = x := by
  cases x <;> rfl

theorem mul_add (a x y : F4) : mul a (add x y) = add (mul a x) (mul a y) := by
  cases a <;> cases x <;> cases y <;> rfl

theorem add_mul (a b x : F4) : mul (add a b) x = add (mul a x) (mul b x) := by
  cases a <;> cases b <;> cases x <;> rfl

theorem chi_add_right (a x y : F4) : chi a (add x y) = chi a x * chi a y := by
  cases a <;> cases x <;> cases y <;> rfl

theorem chi_add_left (a b x : F4) : chi (add a b) x = chi a x * chi b x := by
  cases a <;> cases b <;> cases x <;> rfl

theorem chi_zero_left (x : F4) : chi .zero x = 1 := by
  cases x <;> rfl

theorem chi_zero_right (a : F4) : chi a .zero = 1 := by
  cases a <;> rfl

theorem chi_mul_move (c a x : F4) : chi (mul c a) x = chi c (mul a x) := by
  cases c <;> cases a <;> cases x <;> rfl

theorem sum_chi_all (z : F4) :
    (all.map (fun a => chi a z)).sum = if z = .zero then 4 else 0 := by
  cases z <;> rfl

theorem sum_chi_nonzero (z : F4) :
    (nonzero.map (fun a => chi a z)).sum = if z = .zero then 3 else -1 := by
  cases z <;> rfl

theorem sum_chi_mul_nonzero (w z : F4) :
    (nonzero.map (fun a => chi (mul a w) z)).sum =
      if (nz w && nz z) then -1 else 3 := by
  cases w <;> cases z <;> rfl

end F4

/-! ## Section 2: General List Summation Helpers -/

def sumInt {α : Type} (xs : List α) (f : α → Int) : Int :=
  (xs.map f).sum

theorem sumInt_nil {α : Type} (f : α → Int) : sumInt [] f = 0 := rfl

theorem sumInt_cons {α : Type} (a : α) (xs : List α) (f : α → Int) :
    sumInt (a :: xs) f = f a + sumInt xs f := rfl

theorem sumInt_add {α : Type} (xs : List α) (f g : α → Int) :
    sumInt xs (fun x => f x + g x) = sumInt xs f + sumInt xs g := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    simp only [sumInt_cons, ih]
    omega

theorem sumInt_sub {α : Type} (xs : List α) (f g : α → Int) :
    sumInt xs (fun x => f x - g x) = sumInt xs f - sumInt xs g := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    simp only [sumInt_cons, ih]
    omega

theorem sumInt_const {α : Type} (xs : List α) (c : Int) :
    sumInt xs (fun _ => c) = (xs.length : Int) * c := by
  induction xs with
  | nil => simp [sumInt]
  | cons a xs ih =>
    simp only [sumInt_cons, ih, List.length_cons]
    have h : ((xs.length + 1 : Nat) : Int) = (xs.length : Int) + 1 := by omega
    rw [h, Int.add_mul, Int.one_mul]
    omega

theorem sumInt_mul_left {α : Type} (xs : List α) (c : Int) (f : α → Int) :
    sumInt xs (fun x => c * f x) = c * sumInt xs f := by
  induction xs with
  | nil => simp [sumInt]
  | cons a xs ih =>
    simp only [sumInt_cons, ih, Int.mul_add]

theorem sumInt_mul_right {α : Type} (xs : List α) (f : α → Int) (c : Int) :
    sumInt xs (fun x => f x * c) = sumInt xs f * c := by
  induction xs with
  | nil => simp [sumInt]
  | cons a xs ih =>
    simp only [sumInt_cons, ih, Int.add_mul]

theorem sumInt_congr {α : Type} (xs : List α) (f g : α → Int)
    (h : ∀ x ∈ xs, f x = g x) : sumInt xs f = sumInt xs g := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    simp only [sumInt_cons]
    rw [h a (by simp), ih (fun x hx => h x (by simp [hx]))]

theorem sumInt_le {α : Type} (xs : List α) (f g : α → Int)
    (h : ∀ x ∈ xs, f x ≤ g x) : sumInt xs f ≤ sumInt xs g := by
  induction xs with
  | nil => exact Int.le_refl 0
  | cons a xs ih =>
    simp only [sumInt_cons]
    have h1 := h a (by simp)
    have h2 := ih (fun x hx => h x (by simp [hx]))
    omega

theorem sumInt_nonneg {α : Type} (xs : List α) (f : α → Int)
    (h : ∀ x ∈ xs, 0 ≤ f x) : 0 ≤ sumInt xs f := by
  have := sumInt_le xs (fun _ => 0) f h
  simpa [sumInt_const] using this

theorem sumInt_swap {α β : Type} (xs : List α) (ys : List β) (f : α → β → Int) :
    sumInt xs (fun x => sumInt ys (fun y => f x y)) =
    sumInt ys (fun y => sumInt xs (fun x => f x y)) := by
  induction xs with
  | nil =>
    simp only [sumInt_nil]
    rw [sumInt_const]
    omega
  | cons a xs ih =>
    simp only [sumInt_cons, ih, sumInt_add]

theorem sumInt_append {α : Type} (xs ys : List α) (f : α → Int) :
    sumInt (xs ++ ys) f = sumInt xs f + sumInt ys f := by
  induction xs with
  | nil => simp [sumInt]
  | cons a xs ih =>
    simp only [List.cons_append, sumInt_cons, ih]
    omega

theorem sumInt_map {α β : Type} (xs : List α) (g : α → β) (f : β → Int) :
    sumInt (xs.map g) f = sumInt xs (fun x => f (g x)) := by
  unfold sumInt
  rw [List.map_map]
  rfl

theorem sumInt_flatMap {α β : Type} (xs : List α) (g : α → List β) (f : β → Int) :
    sumInt (xs.flatMap g) f = sumInt xs (fun x => sumInt (g x) f) := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    simp only [List.flatMap_cons, sumInt_append, sumInt_cons, ih]

theorem sumInt_mul_sumInt {α β : Type} (xs : List α) (ys : List β) (f : α → Int) (g : β → Int) :
    sumInt xs f * sumInt ys g = sumInt xs (fun x => sumInt ys (fun y => f x * g y)) := by
  induction xs with
  | nil => simp [sumInt]
  | cons a xs ih =>
    simp only [sumInt_cons, Int.add_mul, ih, sumInt_mul_left]

theorem int_sq_nonneg (x : Int) : 0 ≤ x * x := by
  by_cases h : 0 ≤ x
  · exact Int.mul_nonneg h h
  · have hn : 0 ≤ -x := by omega
    have h2 : 0 ≤ (-x) * (-x) := Int.mul_nonneg hn hn
    rw [Int.neg_mul_neg] at h2
    exact h2

/-! ## Section 3: Universal Integer Convexity and Coset-Collision Lower Bound -/

def cosetLB (M K : Nat) : Nat :=
  (K - M % K) * ((M / K) * (M / K)) + (M % K) * ((M / K + 1) * (M / K + 1))

theorem int_sq_linear_lb (m q : Int) :
    (2 * q + 1) * m - q * (q + 1) ≤ m * m := by
  have h0 : 0 ≤ (m - q) * (m - q - 1) := by
    by_cases hmq : m ≤ q
    · have h3 : 0 ≤ (-(m - q)) * (-(m - q - 1)) :=
        Int.mul_nonneg (by omega) (by omega)
      have h4 : (-(m - q)) * (-(m - q - 1)) = (m - q) * (m - q - 1) :=
        Int.neg_mul_neg (m - q) (m - q - 1)
      omega
    · exact Int.mul_nonneg (by omega) (by omega)
  have hexp : (m - q) * (m - q - 1) = m * m - ((2 * q + 1) * m - q * (q + 1)) := by
    have a1 : (m - q) * (m - q - 1) = (m - q) * m - (m - q) * q - (m - q) * 1 := by
      rw [Int.mul_sub, Int.mul_sub]
    have a2 : (m - q) * m = m * m - q * m := Int.sub_mul m q m
    have a3 : (m - q) * q = m * q - q * q := Int.sub_mul m q q
    have a4 : (2 * q + 1) * m = 2 * (q * m) + m := by
      rw [Int.add_mul, Int.mul_assoc, Int.one_mul]
    have a5 : q * (q + 1) = q * q + q := by
      rw [Int.mul_add, Int.mul_one]
    have a6 : m * q = q * m := Int.mul_comm m q
    omega
  omega

theorem list_sum_sq_ge (xs : List Nat) (q : Nat) :
    (2 * (q : Int) + 1) * sumInt xs (fun m => (m : Int))
      - (xs.length : Int) * ((q : Int) * ((q : Int) + 1))
    ≤ sumInt xs (fun m => (m : Int) * (m : Int)) := by
  have hpt : ∀ m ∈ xs,
      (2 * (q : Int) + 1) * (m : Int) - (q : Int) * ((q : Int) + 1)
        ≤ (m : Int) * (m : Int) := fun m _ => int_sq_linear_lb (m : Int) (q : Int)
  have hsum := sumInt_le xs
    (fun m => (2 * (q : Int) + 1) * (m : Int) - (q : Int) * ((q : Int) + 1))
    (fun m => (m : Int) * (m : Int)) hpt
  rw [sumInt_sub, sumInt_mul_left, sumInt_const] at hsum
  exact hsum

theorem cosetLB_eq_linear (M K : Nat) (hK : 0 < K) :
    (cosetLB M K : Int) =
      (2 * ((M / K : Nat) : Int) + 1) * (M : Int)
        - (K : Int) * (((M / K : Nat) : Int) * (((M / K : Nat) : Int) + 1)) := by
  unfold cosetLB
  have hdiv : K * (M / K) + M % K = M := Nat.div_add_mod M K
  have hlt : M % K < K := Nat.mod_lt M hK
  generalize hq : M / K = q at hdiv ⊢
  generalize hr : M % K = r at hdiv hlt ⊢
  have hM : (M : Int) = (K : Int) * (q : Int) + (r : Int) := by
    rw [← hdiv, Int.natCast_add, Int.natCast_mul]
  have hKr : ((K - r : Nat) : Int) = (K : Int) - (r : Int) := by omega
  have h1 : (((K - r) * (q * q) + r * ((q + 1) * (q + 1)) : Nat) : Int) =
      ((K : Int) - (r : Int)) * ((q : Int) * (q : Int))
        + (r : Int) * (((q : Int) + 1) * ((q : Int) + 1)) := by
    rw [Int.natCast_add, Int.natCast_mul, Int.natCast_mul, Int.natCast_mul,
        Int.natCast_mul, Int.natCast_add, hKr]
    rfl
  rw [h1, hM]
  have e1 : ((K : Int) - (r : Int)) * ((q : Int) * (q : Int)) =
      (K : Int) * ((q : Int) * (q : Int)) - (r : Int) * ((q : Int) * (q : Int)) :=
    Int.sub_mul (K : Int) (r : Int) ((q : Int) * (q : Int))
  have e2 : ((q : Int) + 1) * ((q : Int) + 1) = (q : Int) * (q : Int) + 2 * (q : Int) + 1 := by
    rw [Int.add_mul, Int.mul_add, Int.mul_add, Int.one_mul, Int.mul_one]
    omega
  have e3 : (r : Int) * ((q : Int) * (q : Int) + 2 * (q : Int) + 1) =
      (r : Int) * ((q : Int) * (q : Int)) + 2 * ((r : Int) * (q : Int)) + (r : Int) := by
    rw [Int.mul_add, Int.mul_add, Int.mul_one]
    have : (r : Int) * (2 * (q : Int)) = 2 * ((r : Int) * (q : Int)) := by
      rw [← Int.mul_assoc, Int.mul_comm (r : Int) 2, Int.mul_assoc]
    omega
  have e4 : (2 * (q : Int) + 1) * ((K : Int) * (q : Int) + (r : Int)) =
      2 * ((K : Int) * ((q : Int) * (q : Int))) + (K : Int) * (q : Int)
        + 2 * ((r : Int) * (q : Int)) + (r : Int) := by
    rw [Int.mul_add, Int.add_mul, Int.add_mul, Int.one_mul, Int.one_mul]
    have t1 : (2 * (q : Int)) * ((K : Int) * (q : Int)) =
        2 * ((K : Int) * ((q : Int) * (q : Int))) := by
      rw [Int.mul_assoc, ← Int.mul_assoc (q : Int) (K : Int) (q : Int),
          Int.mul_comm (q : Int) (K : Int), Int.mul_assoc (K : Int) (q : Int) (q : Int)]
    have t2 : (2 * (q : Int)) * (r : Int) = 2 * ((r : Int) * (q : Int)) := by
      rw [Int.mul_assoc, Int.mul_comm (q : Int) (r : Int)]
    omega
  have e5 : (K : Int) * ((q : Int) * ((q : Int) + 1)) =
      (K : Int) * ((q : Int) * (q : Int)) + (K : Int) * (q : Int) := by
    rw [Int.mul_add, Int.mul_one, Int.mul_add]
  rw [e1, e2, e3, e4, e5]
  omega

theorem sumInt_natCast (xs : List Nat) :
    sumInt xs (fun m => (m : Int)) = (xs.sum : Int) := by
  induction xs with
  | nil => rfl
  | cons a tl ih =>
    rw [sumInt_cons, List.sum_cons, Int.natCast_add, ih]

theorem coset_collision_bound (xs : List Nat) (hK : 0 < xs.length) :
    (cosetLB xs.sum xs.length : Int) ≤ sumInt xs (fun m => (m : Int) * (m : Int)) := by
  rw [cosetLB_eq_linear xs.sum xs.length hK, ← sumInt_natCast xs]
  exact list_sum_sq_ge xs (xs.sum / xs.length)

theorem sumInt_indicator_eq_one {β : Type} [DecidableEq β]
    (buckets : List β) (hNodup : buckets.Nodup) (b0 : β) (hMem : b0 ∈ buckets) :
    sumInt buckets (fun b => if b0 = b then (1 : Int) else 0) = 1 := by
  induction buckets with
  | nil => cases hMem
  | cons hd tl ih =>
    simp only [sumInt_cons]
    rw [List.nodup_cons] at hNodup
    rcases List.mem_cons.mp hMem with rfl | htl
    · have hzero : sumInt tl (fun b => if b0 = b then (1 : Int) else 0) = 0 := by
        rw [sumInt_congr tl _ (fun _ => 0)]
        · rw [sumInt_const]; omega
        · intro b hb
          have hne : b0 ≠ b := fun heq => hNodup.1 (heq ▸ hb)
          simp [hne]
      simp [hzero]
    · have hne : b0 ≠ hd := fun heq => hNodup.1 (heq ▸ htl)
      simp [hne, ih hNodup.2 htl]

theorem sumInt_indicator_pair {β : Type} [DecidableEq β]
    (buckets : List β) (hNodup : buckets.Nodup) (a b : β) (ha : a ∈ buckets) :
    sumInt buckets (fun u => (if a = u then (1 : Int) else 0) * (if b = u then (1 : Int) else 0)) =
      if a = b then 1 else 0 := by
  induction buckets with
  | nil => cases ha
  | cons hd tl ih =>
    simp only [sumInt_cons]
    rw [List.nodup_cons] at hNodup
    rcases List.mem_cons.mp ha with rfl | htl
    · have hzero : sumInt tl
          (fun u => (if a = u then (1 : Int) else 0) * (if b = u then (1 : Int) else 0)) = 0 := by
        rw [sumInt_congr tl _ (fun _ => 0)]
        · rw [sumInt_const]; omega
        · intro u hu
          have hne : a ≠ u := fun heq => hNodup.1 (heq ▸ hu)
          simp [hne]
      rw [hzero]
      by_cases hab : a = b
      · subst hab; simp
      · have hba : b ≠ a := fun h => hab h.symm
        simp [hab, hba]
    · have hne : a ≠ hd := fun heq => hNodup.1 (heq ▸ htl)
      simp [hne, ih hNodup.2 htl]

theorem countP_eq_sumInt {α β : Type} [DecidableEq β] (C : List α) (h : α → β) (b : β) :
    ((C.countP (fun x => decide (h x = b)) : Nat) : Int) =
      sumInt C (fun x => if h x = b then (1 : Int) else 0) := by
  induction C with
  | nil => rfl
  | cons a tl ih =>
    rw [List.countP_cons, sumInt_cons]
    by_cases hab : h a = b
    · simp only [hab, decide_true, ↓reduceIte, Int.natCast_add, ih]
      omega
    · simp only [hab, decide_false, Bool.false_eq_true, ↓reduceIte, Int.natCast_add, ih]
      omega

theorem hash_collision_ge_cosetLB {α β : Type} [DecidableEq β]
    (C : List α) (buckets : List β) (h : α → β)
    (hNodup : buckets.Nodup)
    (hMem : ∀ x ∈ C, h x ∈ buckets)
    (hK : 0 < buckets.length) :
    (cosetLB C.length buckets.length : Int) ≤
      sumInt C (fun x => sumInt C (fun y => if h x = h y then (1 : Int) else 0)) := by
  let cnt : β → Nat := fun b => C.countP (fun x => decide (h x = b))
  have hsum_cnt : (buckets.map cnt).sum = C.length := by
    have h1 : ((buckets.map cnt).sum : Int) = sumInt buckets (fun b => (cnt b : Int)) := by
      rw [← sumInt_natCast (buckets.map cnt), sumInt_map]
    have h2 : sumInt buckets (fun b => (cnt b : Int)) = (C.length : Int) := by
      rw [sumInt_congr buckets _ (fun b => sumInt C (fun x => if h x = b then (1 : Int) else 0))
            (fun b _ => countP_eq_sumInt C h b)]
      rw [sumInt_swap]
      rw [sumInt_congr C _ (fun _ => 1)
            (fun x hx => sumInt_indicator_eq_one buckets hNodup (h x) (hMem x hx))]
      rw [sumInt_const]
      omega
    omega
  have hsq : sumInt (buckets.map cnt) (fun m => (m : Int) * (m : Int)) =
      sumInt C (fun x => sumInt C (fun y => if h x = h y then (1 : Int) else 0)) := by
    rw [sumInt_map]
    have hstep : sumInt buckets (fun b => (cnt b : Int) * (cnt b : Int)) =
        sumInt buckets (fun b => sumInt C (fun x => sumInt C (fun y =>
          (if h x = b then (1 : Int) else 0) * (if h y = b then (1 : Int) else 0)))) := by
      apply sumInt_congr
      intro b _
      rw [countP_eq_sumInt C h b, sumInt_mul_sumInt]
    rw [hstep, sumInt_swap]
    apply sumInt_congr
    intro x hx
    rw [sumInt_swap]
    apply sumInt_congr
    intro y _
    exact sumInt_indicator_pair buckets hNodup (h x) (h y) (hMem x hx)
  have hlen : (buckets.map cnt).length = buckets.length := List.length_map cnt
  have hbound := coset_collision_bound (buckets.map cnt) (by rw [hlen]; exact hK)
  rw [hsum_cnt, hlen, hsq] at hbound
  exact hbound

/-! ## Section 4: Constructive q-ary Krawtchouk Polynomials and Exact Identities -/

def binom : Nat → Nat → Nat
  | _,     0     => 1
  | 0,     _ + 1 => 0
  | n + 1, k + 1 => binom n k + binom n (k + 1)

def qKrawtchoukTerm (n q k x j : Nat) : Int :=
  let sgn : Int := if j % 2 = 0 then 1 else -1
  let pw  : Int := ((q - 1 : Int)) ^ (k - j)
  sgn * pw * (binom x j : Int) * (binom (n - x) (k - j) : Int)

def qKrawtchouk (n q k x : Nat) : Int :=
  sumInt (List.range (k + 1)) (fun j => qKrawtchoukTerm n q k x j)

def kraw4 : Nat → Nat → Nat → Int
  | 0,     0,     _     => 1
  | 0,     _ + 1, _     => 0
  | _ + 1, 0,     _     => 1
  | n + 1, k + 1, 0     => kraw4 n (k + 1) 0 + 3 * kraw4 n k 0
  | n + 1, k + 1, x + 1 => kraw4 n (k + 1) x - kraw4 n k x

theorem kraw4_k0 (n x : Nat) : kraw4 n 0 x = 1 := by
  cases n <;> rfl

theorem kraw4_pascal_zero_step : (n k x : Nat) → x ≤ n →
    kraw4 (n + 1) (k + 1) x = kraw4 n (k + 1) x + 3 * kraw4 n k x
  | 0, _, 0, _ => by rfl
  | 0, _, _ + 1, h => by omega
  | n + 1, _, 0, _ => by rfl
  | n + 1, 0, x + 1, h => by
      have hx : x ≤ n := by omega
      have ih := kraw4_pascal_zero_step n 0 x hx
      simp only [kraw4, kraw4_k0] at ih ⊢
      omega
  | n + 1, k + 1, x + 1, h => by
      have hx : x ≤ n := by omega
      have ih1 := kraw4_pascal_zero_step n (k + 1) x hx
      have ih2 := kraw4_pascal_zero_step n k x hx
      simp only [kraw4] at ih1 ih2 ⊢
      omega

theorem kraw4_eq_qKrawtchouk_n6 (k i : Nat) (hk : k ≤ 6) (hi : i ≤ 6) :
    kraw4 6 k i = qKrawtchouk 6 4 k i := by
  match k, i with
  | 0, 0 | 0, 1 | 0, 2 | 0, 3 | 0, 4 | 0, 5 | 0, 6
  | 1, 0 | 1, 1 | 1, 2 | 1, 3 | 1, 4 | 1, 5 | 1, 6
  | 2, 0 | 2, 1 | 2, 2 | 2, 3 | 2, 4 | 2, 5 | 2, 6
  | 3, 0 | 3, 1 | 3, 2 | 3, 3 | 3, 4 | 3, 5 | 3, 6
  | 4, 0 | 4, 1 | 4, 2 | 4, 3 | 4, 4 | 4, 5 | 4, 6
  | 5, 0 | 5, 1 | 5, 2 | 5, 3 | 5, 4 | 5, 5 | 5, 6
  | 6, 0 | 6, 1 | 6, 2 | 6, 3 | 6, 4 | 6, 5 | 6, 6 => decide

theorem krawtchouk_a4_6_3_identity (i : Nat) (hi3 : 3 ≤ i) (hi6 : i ≤ 6) :
    10 - (3 * qKrawtchouk 6 4 2 i + 2 * qKrawtchouk 6 4 3 i + 5 * qKrawtchouk 6 4 6 i) =
      if i = 3 then 192 else 0 := by
  match i with
  | 3 => decide
  | 4 => decide
  | 5 => decide
  | 6 => decide

theorem krawtchouk_a4_6_3_zero :
    3 * qKrawtchouk 6 4 2 0 + 2 * qKrawtchouk 6 4 3 0 + 5 * qKrawtchouk 6 4 6 0 = 5130 := by
  decide

theorem delsarte_lp_a4_6_3_poly (i : Nat) (hi3 : 3 ≤ i) (hi6 : i ≤ 6) :
    6 * qKrawtchouk 6 4 1 i + 3 * qKrawtchouk 6 4 2 i
      + qKrawtchouk 6 4 3 i + qKrawtchouk 6 4 6 i = -10 := by
  match i with
  | 3 => decide
  | 4 => decide
  | 5 => decide
  | 6 => decide

theorem delsarte_lp_a4_6_3_zero :
    6 * qKrawtchouk 6 4 1 0 + 3 * qKrawtchouk 6 4 2 0
      + qKrawtchouk 6 4 3 0 + qKrawtchouk 6 4 6 0 = 1782 := by
  decide

/-! ## Section 5: Length-n Vectors over F_4, Delsarte Positivity, and Monomial Scaling -/

inductive Vec : Nat → Type where
  | nil  : Vec 0
  | cons : {n : Nat} → F4 → Vec n → Vec (n + 1)
  deriving DecidableEq

namespace Vec

def add : {n : Nat} → Vec n → Vec n → Vec n
  | 0,     .nil,       .nil       => .nil
  | _ + 1, .cons a xs, .cons b ys => .cons (F4.add a b) (add xs ys)

def smul (c : F4) : {n : Nat} → Vec n → Vec n
  | 0,     .nil       => .nil
  | _ + 1, .cons a xs => .cons (F4.mul c a) (smul c xs)

def scale : {n : Nat} → Vec n → Vec n → Vec n
  | 0,     .nil,       .nil       => .nil
  | _ + 1, .cons a xs, .cons b ys => .cons (F4.mul a b) (scale xs ys)

def dot : {n : Nat} → Vec n → Vec n → F4
  | 0,     .nil,       .nil       => .zero
  | _ + 1, .cons a xs, .cons b ys => F4.add (F4.mul a b) (dot xs ys)

def chi : {n : Nat} → Vec n → Vec n → Int
  | 0,     .nil,       .nil       => 1
  | _ + 1, .cons a xs, .cons b ys => F4.chi a b * chi xs ys

def wt : {n : Nat} → Vec n → Nat
  | 0,     .nil       => 0
  | _ + 1, .cons a xs => (if F4.nz a then 1 else 0) + wt xs

def dist {n : Nat} (x y : Vec n) : Nat := wt (add x y)

def interCount : {n : Nat} → Vec n → Vec n → Nat
  | 0,     .nil,       .nil       => 0
  | _ + 1, .cons a xs, .cons b ys => (if F4.nz a && F4.nz b then 1 else 0) + interCount xs ys

theorem wt_le {n : Nat} (v : Vec n) : wt v ≤ n := by
  induction v with
  | nil => exact Nat.le_refl 0
  | cons a xs ih =>
    simp only [wt]
    cases a <;> simp [F4.nz] <;> omega

theorem interCount_le {n : Nat} (w z : Vec n) : interCount w z ≤ n := by
  induction w with
  | nil => cases z; exact Nat.le_refl 0
  | cons a xs ih =>
    cases z with
    | cons b ys =>
      simp only [interCount]
      have := ih ys
      cases a <;> cases b <;> simp [F4.nz] <;> omega

theorem dist_self {n : Nat} (x : Vec n) : dist x x = 0 := by
  induction x with
  | nil => rfl
  | cons a xs ih =>
    simp only [dist, add, wt, F4.add_self, F4.nz_zero, Bool.false_eq_true, ↓reduceIte, Nat.zero_add]
    exact ih

theorem dist_eq_zero_iff {n : Nat} (x y : Vec n) : dist x y = 0 ↔ x = y := by
  induction x with
  | nil => cases y; simp [dist, add, wt]
  | cons a xs ih =>
    cases y with
    | cons b ys =>
      simp only [dist, add, wt]
      constructor
      · intro h
        have ha : F4.nz (F4.add a b) = false := by
          cases hnz : F4.nz (F4.add a b) <;> simp [hnz] at h ⊢
        have hab : a = b := by
          cases a <;> cases b <;> simp [F4.add, F4.nz] at ha ⊢
        have hxs : dist xs ys = 0 := by
          simp [ha] at h; exact h
        rw [hab, (ih ys).mp hxs]
      · intro h
        cases h
        simp only [F4.add_self, F4.nz_zero, Bool.false_eq_true, ↓reduceIte, Nat.zero_add]
        exact dist_self xs

theorem chi_add_right {n : Nat} (u x y : Vec n) :
    chi u (add x y) = chi u x * chi u y := by
  induction u with
  | nil => cases x; cases y; rfl
  | cons a us ih =>
    cases x with
    | cons b xs =>
      cases y with
      | cons c ys =>
        simp only [add, chi, F4.chi_add_right, ih]
        rw [Int.mul_assoc, ← Int.mul_assoc (F4.chi a c) (chi us xs) (chi us ys),
            Int.mul_comm (F4.chi a c) (chi us xs),
            Int.mul_assoc (chi us xs) (F4.chi a c) (chi us ys), ← Int.mul_assoc]

theorem chi_add_left {n : Nat} (u v x : Vec n) :
    chi (add u v) x = chi u x * chi v x := by
  induction u with
  | nil => cases v; cases x; rfl
  | cons a us ih =>
    cases v with
    | cons b vs =>
      cases x with
      | cons c xs =>
        simp only [add, chi, F4.chi_add_left, ih]
        rw [Int.mul_assoc, ← Int.mul_assoc (F4.chi b c) (chi us xs) (chi vs xs),
            Int.mul_comm (F4.chi b c) (chi us xs),
            Int.mul_assoc (chi us xs) (F4.chi b c) (chi vs xs), ← Int.mul_assoc]

theorem chi_smul_eq_dot {n : Nat} (c : F4) (g x : Vec n) :
    chi (smul c g) x = F4.chi c (dot g x) := by
  induction g with
  | nil => cases x; simp [smul, dot, chi, F4.chi_zero_right]
  | cons a gs ih =>
    cases x with
    | cons b xs =>
      simp only [smul, dot, chi, F4.chi_add_right, F4.chi_mul_move, ih]

theorem dot_add_right {n : Nat} (g x y : Vec n) :
    dot g (add x y) = F4.add (dot g x) (dot g y) := by
  induction g with
  | nil => cases x; cases y; rfl
  | cons a gs ih =>
    cases x with
    | cons b xs =>
      cases y with
      | cons c ys =>
        simp only [add, dot, F4.mul_add, ih]
        rw [F4.add_assoc, ← F4.add_assoc (F4.mul a c) (dot gs xs) (dot gs ys),
            F4.add_comm (F4.mul a c) (dot gs xs),
            F4.add_assoc (dot gs xs) (F4.mul a c) (dot gs ys), ← F4.add_assoc]

theorem scale_smul {n : Nat} (α : Vec n) (c : F4) (g : Vec n) :
    scale α (smul c g) = smul c (scale α g) := by
  induction α with
  | nil => cases g; rfl
  | cons a as ih =>
    cases g with
    | cons b gs =>
      simp only [scale, smul, ih]
      rw [← F4.mul_assoc, F4.mul_comm a c, F4.mul_assoc]

theorem scale_add {n : Nat} (α g1 g2 : Vec n) :
    scale α (add g1 g2) = add (scale α g1) (scale α g2) := by
  induction α with
  | nil => cases g1; cases g2; rfl
  | cons a as ih =>
    cases g1 with
    | cons b1 gs1 =>
      cases g2 with
      | cons b2 gs2 =>
        simp only [scale, add, F4.mul_add, ih]

/-! ### Universal Delsarte Krawtchouk Positivity over F_4^n -/

def vecsOfWeight : (n k : Nat) → List (Vec n)
  | 0, 0 => [.nil]
  | 0, _ + 1 => []
  | n + 1, 0 => (vecsOfWeight n 0).map (Vec.cons .zero)
  | n + 1, k + 1 =>
      (vecsOfWeight n (k + 1)).map (Vec.cons .zero) ++
      F4.nonzero.flatMap (fun a => (vecsOfWeight n k).map (Vec.cons a))

theorem sum_chi_vecsOfWeight : (n k : Nat) → (z : Vec n) →
    sumInt (vecsOfWeight n k) (fun u => chi u z) = kraw4 n k (wt z)
  | 0, 0, .nil => by simp [vecsOfWeight, sumInt, chi, kraw4]
  | 0, _ + 1, .nil => by simp [vecsOfWeight, sumInt, kraw4]
  | n + 1, 0, .cons b zs => by
      simp only [vecsOfWeight, sumInt_map, chi, F4.chi_zero_left, Int.one_mul]
      rw [sum_chi_vecsOfWeight n 0 zs, kraw4_k0, kraw4_k0]
  | n + 1, k + 1, .cons b zs => by
      simp only [vecsOfWeight, sumInt_append, sumInt_map, sumInt_flatMap, chi,
                 F4.chi_zero_left, Int.one_mul]
      rw [sum_chi_vecsOfWeight n (k + 1) zs]
      have hnz : sumInt F4.nonzero (fun a => sumInt (vecsOfWeight n k) (fun tl => F4.chi a b * chi tl zs)) =
          (if b = .zero then (3 : Int) else -1) * kraw4 n k (wt zs) := by
        have hinner : ∀ a ∈ F4.nonzero,
            sumInt (vecsOfWeight n k) (fun tl => F4.chi a b * chi tl zs) =
            F4.chi a b * kraw4 n k (wt zs) := by
          intro a _
          rw [sumInt_mul_left, sum_chi_vecsOfWeight n k zs]
        rw [sumInt_congr F4.nonzero _ _ hinner, sumInt_mul_right]
        have hch : sumInt F4.nonzero (fun a => F4.chi a b) = if b = .zero then 3 else -1 :=
          F4.sum_chi_nonzero b
        rw [hch]
      rw [hnz]
      cases b with
      | zero =>
        simp only [↓reduceIte, wt, F4.nz_zero, Bool.false_eq_true, Nat.zero_add]
        exact (kraw4_pascal_zero_step n k (wt zs) (wt_le zs)).symm
      | one =>
        simp only [reduceCtorEq, ↓reduceIte, wt, F4.nz_one]
        have h1 : 1 + wt zs = wt zs + 1 := by omega
        rw [h1, kraw4]
        omega
      | two =>
        simp only [reduceCtorEq, ↓reduceIte, wt, F4.nz_two]
        have h1 : 1 + wt zs = wt zs + 1 := by omega
        rw [h1, kraw4]
        omega
      | three =>
        simp only [reduceCtorEq, ↓reduceIte, wt, F4.nz_three]
        have h1 : 1 + wt zs = wt zs + 1 := by omega
        rw [h1, kraw4]
        omega

theorem delsarte_krawtchouk_nonneg {n : Nat} (k : Nat) (C : List (Vec n)) :
    0 ≤ sumInt C (fun x => sumInt C (fun y => kraw4 n k (dist x y))) := by
  have hsq : 0 ≤ sumInt (vecsOfWeight n k) (fun u =>
      sumInt C (fun x => chi u x) * sumInt C (fun y => chi u y)) := by
    apply sumInt_nonneg
    intro u _
    exact int_sq_nonneg (sumInt C (fun x => chi u x))
  have hexp : sumInt (vecsOfWeight n k) (fun u =>
      sumInt C (fun x => chi u x) * sumInt C (fun y => chi u y)) =
      sumInt C (fun x => sumInt C (fun y => kraw4 n k (dist x y))) := by
    have h1 : sumInt (vecsOfWeight n k) (fun u => sumInt C (fun x => chi u x) * sumInt C (fun y => chi u y)) =
        sumInt (vecsOfWeight n k) (fun u => sumInt C (fun x => sumInt C (fun y => chi u (add x y)))) := by
      apply sumInt_congr
      intro u _
      rw [sumInt_mul_sumInt]
      apply sumInt_congr
      intro x _
      apply sumInt_congr
      intro y _
      exact (chi_add_right u x y).symm
    rw [h1, sumInt_swap]
    apply sumInt_congr
    intro x _
    rw [sumInt_swap]
    apply sumInt_congr
    intro y _
    exact sum_chi_vecsOfWeight n k (add x y)
  omega

/-! ### Universal Monomial-Scaling Average over `(F_4^×)^n` -/

def sumScaling : (n : Nat) → (Vec n → Int) → Int
  | 0, f => f .nil
  | n + 1, f => sumInt F4.nonzero (fun a => sumScaling n (fun tl => f (.cons a tl)))

theorem sumScaling_const (n : Nat) (c : Int) :
    sumScaling n (fun _ => c) = (3 : Int) ^ n * c := by
  induction n with
  | zero => simp [sumScaling]
  | succ n ih =>
    simp only [sumScaling, ih]
    rw [sumInt_const]
    have hlen : (F4.nonzero.length : Int) = 3 := rfl
    rw [hlen, Int.pow_succ, Int.mul_comm ((3 : Int) ^ n) 3, Int.mul_assoc]

theorem sumScaling_le (n : Nat) (f g : Vec n → Int) (h : ∀ α, f α ≤ g α) :
    sumScaling n f ≤ sumScaling n g := by
  induction n with
  | zero => exact h .nil
  | succ n ih =>
    simp only [sumScaling]
    apply sumInt_le
    intro a _
    exact ih (fun tl => f (.cons a tl)) (fun tl => g (.cons a tl)) (fun tl => h (.cons a tl))

theorem sumScaling_congr {n : Nat} (f g : Vec n → Int) (h : ∀ α, f α = g α) :
    sumScaling n f = sumScaling n g := by
  have h1 := sumScaling_le n f g (fun α => Int.le_of_eq (h α))
  have h2 := sumScaling_le n g f (fun α => Int.le_of_eq (h α).symm)
  omega

theorem sumScaling_add (n : Nat) (f g : Vec n → Int) :
    sumScaling n (fun α => f α + g α) = sumScaling n f + sumScaling n g := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [sumScaling]
    rw [sumInt_congr F4.nonzero _ (fun a => sumScaling n (fun tl => f (.cons a tl)) +
          sumScaling n (fun tl => g (.cons a tl)))
          (fun a _ => ih (fun tl => f (.cons a tl)) (fun tl => g (.cons a tl)))]
    exact sumInt_add F4.nonzero _ _

theorem sumScaling_mul_left (n : Nat) (k : Int) (g : Vec n → Int) :
    sumScaling n (fun α => k * g α) = k * sumScaling n g := by
  induction n with
  | zero => rfl
  | succ m ihm =>
    simp only [sumScaling]
    rw [sumInt_congr F4.nonzero _ (fun d => k * sumScaling m (fun tl => g (.cons d tl)))
          (fun d _ => ihm (fun tl => g (.cons d tl)))]
    exact sumInt_mul_left F4.nonzero k _

theorem sumScaling_swap_list {β : Type} (n : Nat) (xs : List β) (f : Vec n → β → Int) :
    sumScaling n (fun α => sumInt xs (fun x => f α x)) =
    sumInt xs (fun x => sumScaling n (fun α => f α x)) := by
  induction xs with
  | nil =>
    simp only [sumInt_nil]
    rw [sumScaling_const]
    omega
  | cons a xs ih =>
    simp only [sumInt_cons]
    rw [sumScaling_add, ih]

theorem sum_scaling_chi : (n : Nat) → (w z : Vec n) →
    sumScaling n (fun α => chi (scale α w) z) =
      (3 : Int) ^ (n - interCount w z) * (-1 : Int) ^ (interCount w z)
  | 0, .nil, .nil => by simp [sumScaling, chi, scale, interCount]
  | n + 1, .cons a ws, .cons b zs => by
    simp only [sumScaling, scale, chi, interCount]
    have hstep : ∀ c ∈ F4.nonzero,
        sumScaling n (fun tl => F4.chi (F4.mul c a) b * chi (scale tl ws) zs) =
        F4.chi (F4.mul c a) b * ((3 : Int) ^ (n - interCount ws zs) * (-1 : Int) ^ (interCount ws zs)) := by
      intro c _
      rw [sumScaling_mul_left, sum_scaling_chi n ws zs]
    rw [sumInt_congr F4.nonzero _ _ hstep, sumInt_mul_right]
    have hsum : sumInt F4.nonzero (fun c => F4.chi (F4.mul c a) b) =
        if (F4.nz a && F4.nz b) then -1 else 3 := F4.sum_chi_mul_nonzero a b
    rw [hsum]
    have hle := interCount_le ws zs
    cases hflag : (F4.nz a && F4.nz b)
    · simp only [Bool.false_eq_true, ↓reduceIte, Nat.zero_add]
      have hsub : n + 1 - interCount ws zs = (n - interCount ws zs) + 1 := by omega
      rw [hsub, Int.pow_succ, Int.mul_comm ((3 : Int) ^ (n - interCount ws zs)) 3, Int.mul_assoc]
    · simp only [↓reduceIte]
      have hsub : n + 1 - (1 + interCount ws zs) = n - interCount ws zs := by omega
      have hadd : 1 + interCount ws zs = interCount ws zs + 1 := by omega
      rw [hsub, hadd, Int.pow_succ]
      rw [← Int.mul_assoc, Int.mul_comm (-1 : Int) ((3 : Int) ^ (n - interCount ws zs)),
          Int.mul_assoc, Int.mul_comm (-1 : Int) ((-1 : Int) ^ interCount ws zs)]

/-! ### 1-Row and 2-Row Subspace Coset-Collision Master Lemmas -/

def pairsF4 : List (F4 × F4) :=
  F4.all.flatMap (fun a => F4.all.map (fun b => (a, b)))

theorem mem_pairsF4 (p : F4 × F4) : p ∈ pairsF4 := by
  cases p with
  | mk a b => cases a <;> cases b <;> decide

theorem nodup_pairsF4 : pairsF4.Nodup := by decide

theorem length_pairsF4 : pairsF4.length = 16 := by decide

theorem one_row_coset_ineq {n : Nat} (g : Vec n) (C : List (Vec n)) :
    4 * (cosetLB C.length 4 : Int) ≤
      sumInt C (fun x => sumInt C (fun y =>
        sumInt F4.all (fun c => chi (smul c g) (add x y)))) := by
  have hcol := hash_collision_ge_cosetLB C F4.all (fun x => dot g x)
    F4.nodup_all (fun x _ => F4.mem_all (dot g x)) (by decide)
  have hlen : F4.all.length = 4 := rfl
  rw [hlen] at hcol
  have hmul : 4 * (cosetLB C.length 4 : Int) ≤
      4 * sumInt C (fun x => sumInt C (fun y => if dot g x = dot g y then (1 : Int) else 0)) := by
    omega
  have heq : 4 * sumInt C (fun x => sumInt C (fun y => if dot g x = dot g y then (1 : Int) else 0)) =
      sumInt C (fun x => sumInt C (fun y =>
        sumInt F4.all (fun c => chi (smul c g) (add x y)))) := by
    rw [← sumInt_mul_left]
    apply sumInt_congr
    intro x _
    rw [← sumInt_mul_left]
    apply sumInt_congr
    intro y _
    have hsum : sumInt F4.all (fun c => chi (smul c g) (add x y)) =
        if F4.add (dot g x) (dot g y) = .zero then 4 else 0 := by
      rw [sumInt_congr F4.all _ (fun c => F4.chi c (F4.add (dot g x) (dot g y)))
            (fun c _ => by rw [chi_smul_eq_dot, dot_add_right])]
      exact F4.sum_chi_all (F4.add (dot g x) (dot g y))
    rw [hsum]
    by_cases hxy : dot g x = dot g y
    · have hz : F4.add (dot g x) (dot g y) = .zero := (F4.add_eq_zero_iff _ _).mpr hxy
      rw [hz]; simp only [hxy, ↓reduceIte]; omega
    · have hnz : F4.add (dot g x) (dot g y) ≠ .zero := fun h => hxy ((F4.add_eq_zero_iff _ _).mp h)
      simp only [hnz, hxy, ↓reduceIte]; omega
  omega

theorem two_row_coset_ineq {n : Nat} (g1 g2 : Vec n) (C : List (Vec n)) :
    16 * (cosetLB C.length 16 : Int) ≤
      sumInt C (fun x => sumInt C (fun y =>
        sumInt pairsF4 (fun p => chi (add (smul p.1 g1) (smul p.2 g2)) (add x y)))) := by
  have hcol := hash_collision_ge_cosetLB C pairsF4 (fun x => (dot g1 x, dot g2 x))
    nodup_pairsF4 (fun x _ => mem_pairsF4 _) (by decide)
  rw [length_pairsF4] at hcol
  have hmul : 16 * (cosetLB C.length 16 : Int) ≤
      16 * sumInt C (fun x => sumInt C (fun y =>
        if (dot g1 x, dot g2 x) = (dot g1 y, dot g2 y) then (1 : Int) else 0)) := by
    omega
  have heq : 16 * sumInt C (fun x => sumInt C (fun y =>
        if (dot g1 x, dot g2 x) = (dot g1 y, dot g2 y) then (1 : Int) else 0)) =
      sumInt C (fun x => sumInt C (fun y =>
        sumInt pairsF4 (fun p => chi (add (smul p.1 g1) (smul p.2 g2)) (add x y)))) := by
    rw [← sumInt_mul_left]
    apply sumInt_congr
    intro x _
    rw [← sumInt_mul_left]
    apply sumInt_congr
    intro y _
    have hsum : sumInt pairsF4 (fun p => chi (add (smul p.1 g1) (smul p.2 g2)) (add x y)) =
        (if F4.add (dot g1 x) (dot g1 y) = .zero then (4 : Int) else 0) *
        (if F4.add (dot g2 x) (dot g2 y) = .zero then (4 : Int) else 0) := by
      unfold pairsF4
      rw [sumInt_flatMap]
      have hinner : ∀ a ∈ F4.all,
          sumInt (F4.all.map (fun b => (a, b)))
            (fun p => chi (add (smul p.1 g1) (smul p.2 g2)) (add x y)) =
          F4.chi a (F4.add (dot g1 x) (dot g1 y)) *
            (if F4.add (dot g2 x) (dot g2 y) = .zero then 4 else 0) := by
        intro a _
        rw [sumInt_map]
        rw [sumInt_congr F4.all _ (fun b =>
              F4.chi a (F4.add (dot g1 x) (dot g1 y)) * F4.chi b (F4.add (dot g2 x) (dot g2 y)))
            (fun b _ => by rw [chi_add_left, chi_smul_eq_dot, chi_smul_eq_dot, dot_add_right, dot_add_right])]
        rw [sumInt_mul_left]
        have h2 := F4.sum_chi_all (F4.add (dot g2 x) (dot g2 y))
        exact congrArg (fun t => F4.chi a (F4.add (dot g1 x) (dot g1 y)) * t) h2
      rw [sumInt_congr F4.all _ _ hinner, sumInt_mul_right]
      have h1 := F4.sum_chi_all (F4.add (dot g1 x) (dot g1 y))
      exact congrArg (fun t => t * (if F4.add (dot g2 x) (dot g2 y) = .zero then (4 : Int) else 0)) h1
    rw [hsum]
    by_cases h1 : dot g1 x = dot g1 y
    · have hz1 : F4.add (dot g1 x) (dot g1 y) = .zero := (F4.add_eq_zero_iff _ _).mpr h1
      by_cases h2 : dot g2 x = dot g2 y
      · have hz2 : F4.add (dot g2 x) (dot g2 y) = .zero := (F4.add_eq_zero_iff _ _).mpr h2
        have hp : (dot g1 x, dot g2 x) = (dot g1 y, dot g2 y) := by rw [h1, h2]
        simp only [hp, hz1, hz2, ↓reduceIte]; omega
      · have hnz2 : F4.add (dot g2 x) (dot g2 y) ≠ .zero := fun h => h2 ((F4.add_eq_zero_iff _ _).mp h)
        have hnp : (dot g1 x, dot g2 x) ≠ (dot g1 y, dot g2 y) := fun h => h2 (congrArg Prod.snd h)
        simp only [hnp, hz1, hnz2, ↓reduceIte]; omega
    · have hnz1 : F4.add (dot g1 x) (dot g1 y) ≠ .zero := fun h => h1 ((F4.add_eq_zero_iff _ _).mp h)
      have hnp : (dot g1 x, dot g2 x) ≠ (dot g1 y, dot g2 y) := fun h => h1 (congrArg Prod.fst h)
      simp only [hnp, hnz1, ↓reduceIte]; omega
  omega

end Vec

/-! ## Section 6: Concrete Quaternary Codes of Length 6 and Distance Distribution -/

abbrev Word6 := Fin 6 → F4

def toVec6 (w : Word6) : Vec 6 :=
  .cons (w 0) (.cons (w 1) (.cons (w 2) (.cons (w 3) (.cons (w 4) (.cons (w 5) .nil)))))

def hammingDist (x y : Word6) : Nat :=
  (if x 0 != y 0 then 1 else 0) +
  (if x 1 != y 1 then 1 else 0) +
  (if x 2 != y 2 then 1 else 0) +
  (if x 3 != y 3 then 1 else 0) +
  (if x 4 != y 4 then 1 else 0) +
  (if x 5 != y 5 then 1 else 0)

def get6 : Vec 6 → Fin 6 → F4
  | .cons a0 (.cons a1 (.cons a2 (.cons a3 (.cons a4 (.cons a5 .nil))))), i =>
      match i.val with
      | 0 => a0 | 1 => a1 | 2 => a2 | 3 => a3 | 4 => a4 | _ => a5

theorem get6_0 (a0 a1 a2 a3 a4 a5 : F4) :
    get6 (.cons a0 (.cons a1 (.cons a2 (.cons a3 (.cons a4 (.cons a5 .nil)))))) 0 = a0 := rfl
theorem get6_1 (a0 a1 a2 a3 a4 a5 : F4) :
    get6 (.cons a0 (.cons a1 (.cons a2 (.cons a3 (.cons a4 (.cons a5 .nil)))))) 1 = a1 := rfl
theorem get6_2 (a0 a1 a2 a3 a4 a5 : F4) :
    get6 (.cons a0 (.cons a1 (.cons a2 (.cons a3 (.cons a4 (.cons a5 .nil)))))) 2 = a2 := rfl
theorem get6_3 (a0 a1 a2 a3 a4 a5 : F4) :
    get6 (.cons a0 (.cons a1 (.cons a2 (.cons a3 (.cons a4 (.cons a5 .nil)))))) 3 = a3 := rfl
theorem get6_4 (a0 a1 a2 a3 a4 a5 : F4) :
    get6 (.cons a0 (.cons a1 (.cons a2 (.cons a3 (.cons a4 (.cons a5 .nil)))))) 4 = a4 := rfl
theorem get6_5 (a0 a1 a2 a3 a4 a5 : F4) :
    get6 (.cons a0 (.cons a1 (.cons a2 (.cons a3 (.cons a4 (.cons a5 .nil)))))) 5 = a5 := rfl

theorem get6_toVec6 (w : Word6) (i : Fin 6) : get6 (toVec6 w) i = w i := by
  match i with
  | ⟨0, _⟩ => rfl
  | ⟨1, _⟩ => rfl
  | ⟨2, _⟩ => rfl
  | ⟨3, _⟩ => rfl
  | ⟨4, _⟩ => rfl
  | ⟨5, _⟩ => rfl

theorem toVec6_inj (x y : Word6) (h : toVec6 x = toVec6 y) : x = y := by
  funext i
  rw [← get6_toVec6 x i, ← get6_toVec6 y i, h]

theorem dist_toVec6 (x y : Word6) : Vec.dist (toVec6 x) (toVec6 y) = hammingDist x y := by
  simp only [toVec6, Vec.dist, Vec.add, Vec.wt, hammingDist, F4.nz_add_eq]
  omega

def distCount (C : List (Vec 6)) (i : Nat) : Int :=
  sumInt C (fun x => sumInt C (fun y => if Vec.dist x y = i then 1 else 0))

theorem distCount_nonneg (C : List (Vec 6)) (i : Nat) : 0 ≤ distCount C i := by
  unfold distCount
  apply sumInt_nonneg
  intro x _
  apply sumInt_nonneg
  intro y _
  split <;> omega

theorem distCount_zero (C : List (Vec 6)) (hNodup : C.Nodup) :
    distCount C 0 = (C.length : Int) := by
  unfold distCount
  have hrow : ∀ x ∈ C, sumInt C (fun y => if Vec.dist x y = 0 then (1 : Int) else 0) = 1 := by
    intro x hx
    rw [sumInt_congr C _ (fun y => if x = y then (1 : Int) else 0)
          (fun y _ => by
            by_cases hxy : x = y
            · subst hxy; simp [Vec.dist_self]
            · have hne : Vec.dist x y ≠ 0 := fun h => hxy ((Vec.dist_eq_zero_iff x y).mp h)
              simp [hxy, hne])]
    exact sumInt_indicator_eq_one C hNodup x hx
  rw [sumInt_congr C _ (fun _ => 1) hrow, sumInt_const]
  omega

theorem distCount_eq_zero_of_minDist (C : List (Vec 6))
    (hDist : ∀ x ∈ C, ∀ y ∈ C, x ≠ y → Vec.dist x y ≥ 3)
    (i : Nat) (hi1 : 1 ≤ i) (hi2 : i ≤ 2) :
    distCount C i = 0 := by
  unfold distCount
  rw [sumInt_congr C _ (fun _ => 0)]
  · rw [sumInt_const]; omega
  · intro x hx
    rw [sumInt_congr C _ (fun _ => 0)]
    · rw [sumInt_const]; omega
    · intro y hy
      by_cases hxy : x = y
      · subst hxy
        have h0 : Vec.dist x x = 0 := Vec.dist_self x
        have hne : Vec.dist x x ≠ i := by omega
        simp [hne]
      · have hge := hDist x hx y hy hxy
        have hne : Vec.dist x y ≠ i := by omega
        simp [hne]

theorem sum_pair_by_dist (C : List (Vec 6)) (f : Nat → Int) :
    sumInt C (fun x => sumInt C (fun y => f (Vec.dist x y))) =
      f 0 * distCount C 0 + f 1 * distCount C 1 + f 2 * distCount C 2 +
      f 3 * distCount C 3 + f 4 * distCount C 4 + f 5 * distCount C 5 +
      f 6 * distCount C 6 := by
  have hpt : ∀ x y : Vec 6,
      f (Vec.dist x y) =
        f 0 * (if Vec.dist x y = 0 then 1 else 0) +
        f 1 * (if Vec.dist x y = 1 then 1 else 0) +
        f 2 * (if Vec.dist x y = 2 then 1 else 0) +
        f 3 * (if Vec.dist x y = 3 then 1 else 0) +
        f 4 * (if Vec.dist x y = 4 then 1 else 0) +
        f 5 * (if Vec.dist x y = 5 then 1 else 0) +
        f 6 * (if Vec.dist x y = 6 then 1 else 0) := by
    intro x y
    have hle : Vec.dist x y ≤ 6 := Vec.wt_le (Vec.add x y)
    match hd : Vec.dist x y with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 => simp
    | _ + 7 => omega
  have h1 : sumInt C (fun x => sumInt C (fun y => f (Vec.dist x y))) =
      sumInt C (fun x => sumInt C (fun y =>
        f 0 * (if Vec.dist x y = 0 then 1 else 0) +
        f 1 * (if Vec.dist x y = 1 then 1 else 0) +
        f 2 * (if Vec.dist x y = 2 then 1 else 0) +
        f 3 * (if Vec.dist x y = 3 then 1 else 0) +
        f 4 * (if Vec.dist x y = 4 then 1 else 0) +
        f 5 * (if Vec.dist x y = 5 then 1 else 0) +
        f 6 * (if Vec.dist x y = 6 then 1 else 0))) := by
    apply sumInt_congr; intro x _; apply sumInt_congr; intro y _; exact hpt x y
  rw [h1]
  simp only [sumInt_add, sumInt_mul_left]
  rfl

theorem distCount_sum_total (C : List (Vec 6)) :
    distCount C 0 + distCount C 1 + distCount C 2 + distCount C 3 +
    distCount C 4 + distCount C 5 + distCount C 6 = (C.length : Int) * (C.length : Int) := by
  have h := sum_pair_by_dist C (fun _ => 1)
  simp only [Int.one_mul] at h
  rw [← h]
  rw [sumInt_congr C _ (fun _ => (C.length : Int))
        (fun _ _ => by rw [sumInt_const]; omega)]
  rw [sumInt_const]

theorem distCount_sum_ge3 (C : List (Vec 6)) (hNodup : C.Nodup)
    (hDist : ∀ x ∈ C, ∀ y ∈ C, x ≠ y → Vec.dist x y ≥ 3) :
    distCount C 3 + distCount C 4 + distCount C 5 + distCount C 6 =
      (C.length : Int) * (C.length : Int) - (C.length : Int) := by
  have htot := distCount_sum_total C
  have h0 := distCount_zero C hNodup
  have h1 := distCount_eq_zero_of_minDist C hDist 1 (by omega) (by omega)
  have h2 := distCount_eq_zero_of_minDist C hDist 2 (by omega) (by omega)
  omega

theorem delsarte_n6_ineq (C : List (Vec 6)) (hNodup : C.Nodup)
    (hDist : ∀ x ∈ C, ∀ y ∈ C, x ≠ y → Vec.dist x y ≥ 3)
    (k : Nat) (hk : k ≤ 6) :
    0 ≤ qKrawtchouk 6 4 k 0 * (C.length : Int) +
        qKrawtchouk 6 4 k 3 * distCount C 3 +
        qKrawtchouk 6 4 k 4 * distCount C 4 +
        qKrawtchouk 6 4 k 5 * distCount C 5 +
        qKrawtchouk 6 4 k 6 * distCount C 6 := by
  have hnn := Vec.delsarte_krawtchouk_nonneg k C
  rw [sum_pair_by_dist C (fun i => kraw4 6 k i)] at hnn
  have h0 := distCount_zero C hNodup
  have h1 := distCount_eq_zero_of_minDist C hDist 1 (by omega) (by omega)
  have h2 := distCount_eq_zero_of_minDist C hDist 2 (by omega) (by omega)
  rw [h0, h1, h2] at hnn
  rw [kraw4_eq_qKrawtchouk_n6 k 0 hk (by omega),
      kraw4_eq_qKrawtchouk_n6 k 3 hk (by omega),
      kraw4_eq_qKrawtchouk_n6 k 4 hk (by omega),
      kraw4_eq_qKrawtchouk_n6 k 5 hk (by omega),
      kraw4_eq_qKrawtchouk_n6 k 6 hk (by omega)] at hnn
  omega

/-! ## Section 7: Exact Monomial-Averaged Subspace Inequalities for n = 6, q = 4 -/

/-! ### 7.1 Coordinate-Triple Projection `COORD_s=3` (20 triples, 64 cosets) -/

def triplesF4 : List (F4 × F4 × F4) :=
  F4.all.flatMap (fun a => F4.all.flatMap (fun b => F4.all.map (fun c => (a, b, c))))

theorem mem_triplesF4 (t : F4 × F4 × F4) : t ∈ triplesF4 := by
  cases t with
  | mk a bc =>
    cases bc with
    | mk b c => cases a <;> cases b <;> cases c <;> decide

theorem nodup_triplesF4 : triplesF4.Nodup := by decide

theorem length_triplesF4 : triplesF4.length = 64 := by decide

def triples6 : List (Fin 6 × Fin 6 × Fin 6) :=
  [(0,1,2), (0,1,3), (0,1,4), (0,1,5), (0,2,3),
   (0,2,4), (0,2,5), (0,3,4), (0,3,5), (0,4,5),
   (1,2,3), (1,2,4), (1,2,5), (1,3,4), (1,3,5),
   (1,4,5), (2,3,4), (2,3,5), (2,4,5), (3,4,5)]

def boolWt6 (b0 b1 b2 b3 b4 b5 : Bool) : Nat :=
  (if b0 then 1 else 0) + (if b1 then 1 else 0) + (if b2 then 1 else 0) +
  (if b3 then 1 else 0) + (if b4 then 1 else 0) + (if b5 then 1 else 0)

def getBool6 (b0 b1 b2 b3 b4 b5 : Bool) (i : Fin 6) : Bool :=
  match i.val with
  | 0 => b0 | 1 => b1 | 2 => b2 | 3 => b3 | 4 => b4 | _ => b5

def coord3Coeff (w : Nat) : Int :=
  match w with
  | 0 => 20 | 1 => 10 | 2 => 4 | 3 => 1 | _ => 0

theorem coord3_bool_sum (b0 b1 b2 b3 b4 b5 : Bool) :
    sumInt triples6 (fun t =>
      if !getBool6 b0 b1 b2 b3 b4 b5 t.1 &&
         !getBool6 b0 b1 b2 b3 b4 b5 t.2.1 &&
         !getBool6 b0 b1 b2 b3 b4 b5 t.2.2 then 1 else 0) =
    coord3Coeff (boolWt6 b0 b1 b2 b3 b4 b5) := by
  cases b0 <;> cases b1 <;> cases b2 <;> cases b3 <;> cases b4 <;> cases b5 <;> rfl

theorem get6_eq_iff_not_getBool6 (x0 x1 x2 x3 x4 x5 y0 y1 y2 y3 y4 y5 : F4) (i : Fin 6) :
    (get6 (.cons x0 (.cons x1 (.cons x2 (.cons x3 (.cons x4 (.cons x5 .nil)))))) i ==
     get6 (.cons y0 (.cons y1 (.cons y2 (.cons y3 (.cons y4 (.cons y5 .nil)))))) i) =
    !getBool6 (x0 != y0) (x1 != y1) (x2 != y2) (x3 != y3) (x4 != y4) (x5 != y5) i := by
  match i with
  | ⟨0, _⟩ => change (x0 == y0) = !(x0 != y0); simp [bne]
  | ⟨1, _⟩ => change (x1 == y1) = !(x1 != y1); simp [bne]
  | ⟨2, _⟩ => change (x2 == y2) = !(x2 != y2); simp [bne]
  | ⟨3, _⟩ => change (x3 == y3) = !(x3 != y3); simp [bne]
  | ⟨4, _⟩ => change (x4 == y4) = !(x4 != y4); simp [bne]
  | ⟨5, _⟩ => change (x5 == y5) = !(x5 != y5); simp [bne]

theorem coord3_collision_ineq (C : List (Vec 6)) (hNodup : C.Nodup)
    (hDist : ∀ x ∈ C, ∀ y ∈ C, x ≠ y → Vec.dist x y ≥ 3) :
    20 * (cosetLB C.length 64 : Int) ≤ 20 * (C.length : Int) + distCount C 3 := by
  have hsingle : ∀ t ∈ triples6,
      (cosetLB C.length 64 : Int) ≤
        sumInt C (fun x => sumInt C (fun y =>
          if (get6 x t.1, get6 x t.2.1, get6 x t.2.2) =
             (get6 y t.1, get6 y t.2.1, get6 y t.2.2) then (1 : Int) else 0)) := by
    intro t _
    have h := hash_collision_ge_cosetLB C triplesF4
      (fun x => (get6 x t.1, get6 x t.2.1, get6 x t.2.2))
      nodup_triplesF4 (fun x _ => mem_triplesF4 _) (by decide)
    rw [length_triplesF4] at h
    exact h
  have hsum := sumInt_le triples6
    (fun _ => (cosetLB C.length 64 : Int))
    (fun t => sumInt C (fun x => sumInt C (fun y =>
      if (get6 x t.1, get6 x t.2.1, get6 x t.2.2) =
         (get6 y t.1, get6 y t.2.1, get6 y t.2.2) then (1 : Int) else 0)))
    hsingle
  rw [sumInt_const] at hsum
  have hlen : (triples6.length : Int) = 20 := rfl
  rw [hlen, sumInt_swap] at hsum
  have hswap : sumInt C (fun x => sumInt triples6 (fun t => sumInt C (fun y =>
      if (get6 x t.1, get6 x t.2.1, get6 x t.2.2) =
         (get6 y t.1, get6 y t.2.1, get6 y t.2.2) then (1 : Int) else 0))) =
      sumInt C (fun x => sumInt C (fun y => coord3Coeff (Vec.dist x y))) := by
    apply sumInt_congr
    intro x _
    rw [sumInt_swap]
    apply sumInt_congr
    intro y _
    cases x with | cons x0 xs1 => cases xs1 with | cons x1 xs2 => cases xs2 with
    | cons x2 xs3 => cases xs3 with | cons x3 xs4 => cases xs4 with
    | cons x4 xs5 => cases xs5 with | cons x5 xs6 => cases xs6 with | nil =>
    cases y with | cons y0 ys1 => cases ys1 with | cons y1 ys2 => cases ys2 with
    | cons y2 ys3 => cases ys3 with | cons y3 ys4 => cases ys4 with
    | cons y4 ys5 => cases ys5 with | cons y5 ys6 => cases ys6 with | nil =>
    have hpt : ∀ t ∈ triples6,
        (if (get6 (.cons x0 (.cons x1 (.cons x2 (.cons x3 (.cons x4 (.cons x5 .nil)))))) t.1,
             get6 (.cons x0 (.cons x1 (.cons x2 (.cons x3 (.cons x4 (.cons x5 .nil)))))) t.2.1,
             get6 (.cons x0 (.cons x1 (.cons x2 (.cons x3 (.cons x4 (.cons x5 .nil)))))) t.2.2) =
            (get6 (.cons y0 (.cons y1 (.cons y2 (.cons y3 (.cons y4 (.cons y5 .nil)))))) t.1,
             get6 (.cons y0 (.cons y1 (.cons y2 (.cons y3 (.cons y4 (.cons y5 .nil)))))) t.2.1,
             get6 (.cons y0 (.cons y1 (.cons y2 (.cons y3 (.cons y4 (.cons y5 .nil)))))) t.2.2)
         then (1 : Int) else 0) =
        (if !getBool6 (x0 != y0) (x1 != y1) (x2 != y2) (x3 != y3) (x4 != y4) (x5 != y5) t.1 &&
            !getBool6 (x0 != y0) (x1 != y1) (x2 != y2) (x3 != y3) (x4 != y4) (x5 != y5) t.2.1 &&
            !getBool6 (x0 != y0) (x1 != y1) (x2 != y2) (x3 != y3) (x4 != y4) (x5 != y5) t.2.2
         then 1 else 0) := by
      intro t _
      have e1 := get6_eq_iff_not_getBool6 x0 x1 x2 x3 x4 x5 y0 y1 y2 y3 y4 y5 t.1
      have e2 := get6_eq_iff_not_getBool6 x0 x1 x2 x3 x4 x5 y0 y1 y2 y3 y4 y5 t.2.1
      have e3 := get6_eq_iff_not_getBool6 x0 x1 x2 x3 x4 x5 y0 y1 y2 y3 y4 y5 t.2.2
      rw [← e1, ← e2, ← e3]
      by_cases h1 : get6 (.cons x0 (.cons x1 (.cons x2 (.cons x3 (.cons x4 (.cons x5 .nil)))))) t.1 =
                    get6 (.cons y0 (.cons y1 (.cons y2 (.cons y3 (.cons y4 (.cons y5 .nil)))))) t.1
      · by_cases h2 : get6 (.cons x0 (.cons x1 (.cons x2 (.cons x3 (.cons x4 (.cons x5 .nil)))))) t.2.1 =
                      get6 (.cons y0 (.cons y1 (.cons y2 (.cons y3 (.cons y4 (.cons y5 .nil)))))) t.2.1
        · by_cases h3 : get6 (.cons x0 (.cons x1 (.cons x2 (.cons x3 (.cons x4 (.cons x5 .nil)))))) t.2.2 =
                        get6 (.cons y0 (.cons y1 (.cons y2 (.cons y3 (.cons y4 (.cons y5 .nil)))))) t.2.2
          · simp [h1, h2, h3]
          · simp [h1, h2, h3]
        · simp [h1, h2]
      · simp [h1]
    rw [sumInt_congr triples6 _ _ hpt, coord3_bool_sum]
    simp only [Vec.dist, Vec.add, Vec.wt, F4.nz_add_eq, boolWt6]
    have h0 : ((if (x0 != y0) = true then 1 else 0) + ((if (x1 != y1) = true then 1 else 0) +
        ((if (x2 != y2) = true then 1 else 0) + ((if (x3 != y3) = true then 1 else 0) +
        ((if (x4 != y4) = true then 1 else 0) + ((if (x5 != y5) = true then 1 else 0) + 0)))))) =
        (if (x0 != y0) = true then 1 else 0) + (if (x1 != y1) = true then 1 else 0) +
        (if (x2 != y2) = true then 1 else 0) + (if (x3 != y3) = true then 1 else 0) +
        (if (x4 != y4) = true then 1 else 0) + (if (x5 != y5) = true then 1 else 0) := by omega
    rw [h0]
  rw [hswap, sum_pair_by_dist C coord3Coeff] at hsum
  have h0 := distCount_zero C hNodup
  have h1 := distCount_eq_zero_of_minDist C hDist 1 (by omega) (by omega)
  have h2 := distCount_eq_zero_of_minDist C hDist 2 (by omega) (by omega)
  simp only [coord3Coeff] at hsum
  omega

/-! ### 7.2 Repetition Subspace `R6` (1D span of `(1,1,1,1,1,1)`, 4 cosets) -/

def vecAllOnes6 : Vec 6 :=
  .cons .one (.cons .one (.cons .one (.cons .one (.cons .one (.cons .one .nil)))))

theorem interCount_smul_allOnes6 (c : F4) (z : Vec 6) :
    Vec.interCount (Vec.smul c vecAllOnes6) z = if c = .zero then 0 else Vec.wt z := by
  cases z with | cons a0 z1 => cases z1 with | cons a1 z2 => cases z2 with
  | cons a2 z3 => cases z3 with | cons a3 z4 => cases z4 with
  | cons a4 z5 => cases z5 with | cons a5 z6 => cases z6 with | nil =>
  cases c <;>
    simp [vecAllOnes6, Vec.smul, Vec.interCount, Vec.wt, F4.mul_one,
          F4.nz_zero, F4.nz_one, F4.nz_two, F4.nz_three]

def r6Coeff (w : Nat) : Int :=
  match w with
  | 0 => 243 | 1 => 0 | 2 => 81 | 3 => 54 | 4 => 63 | 5 => 60 | _ => 61

theorem r6_scaling_eval (z : Vec 6) :
    Vec.sumScaling 6 (fun α => sumInt F4.all (fun c =>
      Vec.chi (Vec.smul c (Vec.scale α vecAllOnes6)) z)) =
    12 * r6Coeff (Vec.wt z) := by
  have hswap : Vec.sumScaling 6 (fun α => sumInt F4.all (fun c =>
      Vec.chi (Vec.smul c (Vec.scale α vecAllOnes6)) z)) =
      sumInt F4.all (fun c => Vec.sumScaling 6 (fun α =>
        Vec.chi (Vec.scale α (Vec.smul c vecAllOnes6)) z)) := by
    rw [Vec.sumScaling_swap_list]
    apply sumInt_congr
    intro c _
    exact Vec.sumScaling_congr _ _ (fun α => by rw [Vec.scale_smul])
  rw [hswap]
  have hterm : ∀ c ∈ F4.all,
      Vec.sumScaling 6 (fun α => Vec.chi (Vec.scale α (Vec.smul c vecAllOnes6)) z) =
        if c = .zero then 729 else (3 : Int) ^ (6 - Vec.wt z) * (-1 : Int) ^ (Vec.wt z) := by
    intro c _
    rw [Vec.sum_scaling_chi, interCount_smul_allOnes6]
    cases c <;> simp
  rw [sumInt_congr F4.all _ _ hterm]
  have hwle : Vec.wt z ≤ 6 := Vec.wt_le z
  generalize hw : Vec.wt z = w at hwle ⊢
  match w with
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 => decide
  | _ + 7 => omega

theorem r6_collision_ineq (C : List (Vec 6)) (hNodup : C.Nodup)
    (hDist : ∀ x ∈ C, ∀ y ∈ C, x ≠ y → Vec.dist x y ≥ 3) :
    243 * (cosetLB C.length 4 : Int) ≤
      243 * (C.length : Int) + 54 * distCount C 3 + 63 * distCount C 4 +
      60 * distCount C 5 + 61 * distCount C 6 := by
  have hle := Vec.sumScaling_le 6
    (fun _ => 4 * (cosetLB C.length 4 : Int))
    (fun α => sumInt C (fun x => sumInt C (fun y =>
      sumInt F4.all (fun c => Vec.chi (Vec.smul c (Vec.scale α vecAllOnes6)) (Vec.add x y)))))
    (fun α => Vec.one_row_coset_ineq (Vec.scale α vecAllOnes6) C)
  rw [Vec.sumScaling_const, Vec.sumScaling_swap_list] at hle
  have hrhs : sumInt C (fun x => Vec.sumScaling 6 (fun α => sumInt C (fun y =>
      sumInt F4.all (fun c => Vec.chi (Vec.smul c (Vec.scale α vecAllOnes6)) (Vec.add x y))))) =
      sumInt C (fun x => sumInt C (fun y => 12 * r6Coeff (Vec.dist x y))) := by
    apply sumInt_congr
    intro x _
    rw [Vec.sumScaling_swap_list]
    apply sumInt_congr
    intro y _
    exact r6_scaling_eval (Vec.add x y)
  rw [hrhs, sum_pair_by_dist C (fun i => 12 * r6Coeff i)] at hle
  have h0 := distCount_zero C hNodup
  have h1 := distCount_eq_zero_of_minDist C hDist 1 (by omega) (by omega)
  have h2 := distCount_eq_zero_of_minDist C hDist 2 (by omega) (by omega)
  have hpow : (3 : Int) ^ 6 = 729 := rfl
  simp only [r6Coeff, hpow] at hle
  omega

/-! ### 7.3 Subspace `R3+R3` (2D direct sum of two length-3 repetition blocks, 16 cosets) -/

def mkMask6 (b0 b1 b2 b3 b4 b5 : Bool) : Vec 6 :=
  .cons (if b0 then .one else .zero)
  (.cons (if b1 then .one else .zero)
  (.cons (if b2 then .one else .zero)
  (.cons (if b3 then .one else .zero)
  (.cons (if b4 then .one else .zero)
  (.cons (if b5 then .one else .zero) .nil)))))

def tripleMask (t : Fin 6 × Fin 6 × Fin 6) : Vec 6 :=
  let mem (i : Fin 6) : Bool := (i == t.1) || (i == t.2.1) || (i == t.2.2)
  mkMask6 (mem 0) (mem 1) (mem 2) (mem 3) (mem 4) (mem 5)

def tripleCompMask (t : Fin 6 × Fin 6 × Fin 6) : Vec 6 :=
  let mem (i : Fin 6) : Bool := !((i == t.1) || (i == t.2.1) || (i == t.2.2))
  mkMask6 (mem 0) (mem 1) (mem 2) (mem 3) (mem 4) (mem 5)

def r3r3F3 (a : Nat) : Int :=
  match a with
  | 0 => 108 | 1 => 0 | 2 => 36 | _ => 24

def r3r3Coeff (w : Nat) : Int :=
  match w with
  | 0 => 405 | 1 => 0 | 2 => 54 | 3 => 9 | 4 => 27 | 5 => 30 | _ => 20

def maskInterBool (m0 m1 m2 m3 m4 m5 z0 z1 z2 z3 z4 z5 : Bool) : Nat :=
  (if m0 && z0 then 1 else 0) + (if m1 && z1 then 1 else 0) +
  (if m2 && z2 then 1 else 0) + (if m3 && z3 then 1 else 0) +
  (if m4 && z4 then 1 else 0) + (if m5 && z5 then 1 else 0)

theorem interCount_le_wt : {n : Nat} → (u v : Vec n) → Vec.interCount u v ≤ Vec.wt u
  | 0, .nil, .nil => Nat.le_refl 0
  | _ + 1, .cons a us, .cons b vs => by
      have ih := interCount_le_wt us vs
      simp only [Vec.interCount, Vec.wt]
      cases a <;> cases b <;> simp [F4.nz] <;> omega

theorem r3r3_single_scaling (t : Fin 6 × Fin 6 × Fin 6) (ht : t ∈ triples6) (z : Vec 6) :
    Vec.sumScaling 6 (fun α => sumInt Vec.pairsF4 (fun p =>
      Vec.chi (Vec.add (Vec.smul p.1 (Vec.scale α (tripleMask t)))
                       (Vec.smul p.2 (Vec.scale α (tripleCompMask t)))) z)) =
    r3r3F3 (Vec.interCount (tripleMask t) z) * r3r3F3 (Vec.interCount (tripleCompMask t) z) := by
  have hswap : Vec.sumScaling 6 (fun α => sumInt Vec.pairsF4 (fun p =>
      Vec.chi (Vec.add (Vec.smul p.1 (Vec.scale α (tripleMask t)))
                       (Vec.smul p.2 (Vec.scale α (tripleCompMask t)))) z)) =
      sumInt Vec.pairsF4 (fun p => Vec.sumScaling 6 (fun α =>
        Vec.chi (Vec.scale α (Vec.add (Vec.smul p.1 (tripleMask t))
                                      (Vec.smul p.2 (tripleCompMask t)))) z)) := by
    rw [Vec.sumScaling_swap_list]
    apply sumInt_congr
    intro p _
    exact Vec.sumScaling_congr _ _ (fun α => by rw [Vec.scale_add, Vec.scale_smul, Vec.scale_smul])
  rw [hswap]
  have hterm : ∀ p ∈ Vec.pairsF4,
      Vec.sumScaling 6 (fun α =>
        Vec.chi (Vec.scale α (Vec.add (Vec.smul p.1 (tripleMask t))
                                      (Vec.smul p.2 (tripleCompMask t)))) z) =
      (3 : Int) ^ (6 - ((if F4.nz p.1 then Vec.interCount (tripleMask t) z else 0) +
                        (if F4.nz p.2 then Vec.interCount (tripleCompMask t) z else 0))) *
      (-1 : Int) ^ ((if F4.nz p.1 then Vec.interCount (tripleMask t) z else 0) +
                    (if F4.nz p.2 then Vec.interCount (tripleCompMask t) z else 0)) := by
    intro p _
    rw [Vec.sum_scaling_chi]
    have hic : Vec.interCount (Vec.add (Vec.smul p.1 (tripleMask t))
                                       (Vec.smul p.2 (tripleCompMask t))) z =
        (if F4.nz p.1 then Vec.interCount (tripleMask t) z else 0) +
        (if F4.nz p.2 then Vec.interCount (tripleCompMask t) z else 0) := by
      cases z with | cons z0 z1 => cases z1 with | cons z1 z2 => cases z2 with
      | cons z2 z3 => cases z3 with | cons z3 z4 => cases z4 with
      | cons z4 z5 => cases z5 with | cons z5 z6 => cases z6 with | nil =>
      have hcoord : ∀ (m : Bool) (c1 c2 zv : F4),
          (if F4.nz (F4.add (F4.mul c1 (if m then .one else .zero))
                            (F4.mul c2 (if !m then .one else .zero))) && F4.nz zv then 1 else 0) =
          (if F4.nz c1 then (if F4.nz (if m then .one else .zero) && F4.nz zv then 1 else 0) else 0) +
          (if F4.nz c2 then (if F4.nz (if !m then .one else .zero) && F4.nz zv then 1 else 0) else 0) := by
        intro m c1 c2 zv
        cases m <;> cases c1 <;> cases c2 <;> cases zv <;> rfl
      simp only [tripleMask, tripleCompMask, mkMask6, Vec.smul, Vec.add, Vec.interCount]
      have c0 := hcoord ((0 == t.1) || (0 == t.2.1) || (0 == t.2.2)) p.1 p.2 z0
      have c1 := hcoord ((1 == t.1) || (1 == t.2.1) || (1 == t.2.2)) p.1 p.2 z1
      have c2 := hcoord ((2 == t.1) || (2 == t.2.1) || (2 == t.2.2)) p.1 p.2 z2
      have c3 := hcoord ((3 == t.1) || (3 == t.2.1) || (3 == t.2.2)) p.1 p.2 z3
      have c4 := hcoord ((4 == t.1) || (4 == t.2.1) || (4 == t.2.2)) p.1 p.2 z4
      have c5 := hcoord ((5 == t.1) || (5 == t.2.1) || (5 == t.2.2)) p.1 p.2 z5
      cases hp1 : F4.nz p.1 <;> cases hp2 : F4.nz p.2 <;>
        simp only [hp1, hp2, Bool.false_eq_true, ↓reduceIte] at c0 c1 c2 c3 c4 c5 ⊢ <;> omega
    rw [hic]
  rw [sumInt_congr Vec.pairsF4 _ _ hterm]
  have hab : Vec.interCount (tripleMask t) z ≤ 3 ∧ Vec.interCount (tripleCompMask t) z ≤ 3 := by
    have hwt : Vec.wt (tripleMask t) = 3 ∧ Vec.wt (tripleCompMask t) = 3 := by
      unfold triples6 at ht
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
      rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
                     rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        exact ⟨rfl, rfl⟩
    exact ⟨Nat.le_trans (interCount_le_wt _ _) (Nat.le_of_eq hwt.1),
           Nat.le_trans (interCount_le_wt _ _) (Nat.le_of_eq hwt.2)⟩
  have ha3 : Vec.interCount (tripleMask t) z ≤ 3 := hab.1
  have hb3 : Vec.interCount (tripleCompMask t) z ≤ 3 := hab.2
  generalize ha : Vec.interCount (tripleMask t) z = a at ha3 ⊢
  generalize hb : Vec.interCount (tripleCompMask t) z = b at hb3 ⊢
  match a, b with
  | 0, 0 | 0, 1 | 0, 2 | 0, 3
  | 1, 0 | 1, 1 | 1, 2 | 1, 3
  | 2, 0 | 2, 1 | 2, 2 | 2, 3
  | 3, 0 | 3, 1 | 3, 2 | 3, 3 => decide

def tripleInterBool (t : Fin 6 × Fin 6 × Fin 6) (b0 b1 b2 b3 b4 b5 : Bool) : Nat :=
  let mem (i : Fin 6) : Bool := (i == t.1) || (i == t.2.1) || (i == t.2.2)
  maskInterBool (mem 0) (mem 1) (mem 2) (mem 3) (mem 4) (mem 5) b0 b1 b2 b3 b4 b5

def tripleCompInterBool (t : Fin 6 × Fin 6 × Fin 6) (b0 b1 b2 b3 b4 b5 : Bool) : Nat :=
  let mem (i : Fin 6) : Bool := !((i == t.1) || (i == t.2.1) || (i == t.2.2))
  maskInterBool (mem 0) (mem 1) (mem 2) (mem 3) (mem 4) (mem 5) b0 b1 b2 b3 b4 b5

theorem r3r3_bool_sum (b0 b1 b2 b3 b4 b5 : Bool) :
    sumInt triples6 (fun t =>
      r3r3F3 (tripleInterBool t b0 b1 b2 b3 b4 b5) *
      r3r3F3 (tripleCompInterBool t b0 b1 b2 b3 b4 b5)) =
    576 * r3r3Coeff (boolWt6 b0 b1 b2 b3 b4 b5) := by
  cases b0 <;> cases b1 <;> cases b2 <;> cases b3 <;> cases b4 <;> cases b5 <;> rfl

theorem r3r3_collision_ineq (C : List (Vec 6)) (hNodup : C.Nodup)
    (hDist : ∀ x ∈ C, ∀ y ∈ C, x ≠ y → Vec.dist x y ≥ 3) :
    405 * (cosetLB C.length 16 : Int) ≤
      405 * (C.length : Int) + 9 * distCount C 3 + 27 * distCount C 4 +
      30 * distCount C 5 + 20 * distCount C 6 := by
  have hsingle : ∀ t ∈ triples6,
      (3 : Int) ^ 6 * (16 * (cosetLB C.length 16 : Int)) ≤
        sumInt C (fun x => sumInt C (fun y =>
          r3r3F3 (Vec.interCount (tripleMask t) (Vec.add x y)) *
          r3r3F3 (Vec.interCount (tripleCompMask t) (Vec.add x y)))) := by
    intro t ht
    have hle := Vec.sumScaling_le 6
      (fun _ => 16 * (cosetLB C.length 16 : Int))
      (fun α => sumInt C (fun x => sumInt C (fun y =>
        sumInt Vec.pairsF4 (fun p =>
          Vec.chi (Vec.add (Vec.smul p.1 (Vec.scale α (tripleMask t)))
                           (Vec.smul p.2 (Vec.scale α (tripleCompMask t)))) (Vec.add x y)))))
      (fun α => Vec.two_row_coset_ineq (Vec.scale α (tripleMask t)) (Vec.scale α (tripleCompMask t)) C)
    rw [Vec.sumScaling_const, Vec.sumScaling_swap_list] at hle
    have hrhs : sumInt C (fun x => Vec.sumScaling 6 (fun α => sumInt C (fun y =>
        sumInt Vec.pairsF4 (fun p =>
          Vec.chi (Vec.add (Vec.smul p.1 (Vec.scale α (tripleMask t)))
                           (Vec.smul p.2 (Vec.scale α (tripleCompMask t)))) (Vec.add x y))))) =
        sumInt C (fun x => sumInt C (fun y =>
          r3r3F3 (Vec.interCount (tripleMask t) (Vec.add x y)) *
          r3r3F3 (Vec.interCount (tripleCompMask t) (Vec.add x y)))) := by
      apply sumInt_congr
      intro x _
      rw [Vec.sumScaling_swap_list]
      apply sumInt_congr
      intro y _
      exact r3r3_single_scaling t ht (Vec.add x y)
    rw [hrhs] at hle
    exact hle
  have hsum := sumInt_le triples6
    (fun _ => (3 : Int) ^ 6 * (16 * (cosetLB C.length 16 : Int)))
    (fun t => sumInt C (fun x => sumInt C (fun y =>
      r3r3F3 (Vec.interCount (tripleMask t) (Vec.add x y)) *
      r3r3F3 (Vec.interCount (tripleCompMask t) (Vec.add x y)))))
    hsingle
  rw [sumInt_const, sumInt_swap] at hsum
  have hrhs : sumInt C (fun x => sumInt triples6 (fun t => sumInt C (fun y =>
      r3r3F3 (Vec.interCount (tripleMask t) (Vec.add x y)) *
      r3r3F3 (Vec.interCount (tripleCompMask t) (Vec.add x y))))) =
      sumInt C (fun x => sumInt C (fun y => 576 * r3r3Coeff (Vec.dist x y))) := by
    apply sumInt_congr
    intro x _
    rw [sumInt_swap]
    apply sumInt_congr
    intro y _
    generalize hz : Vec.add x y = z
    have hdist : Vec.dist x y = Vec.wt z := by rw [Vec.dist, hz]
    rw [hdist]
    cases z with | cons z0 z1 => cases z1 with | cons z1 z2 => cases z2 with
    | cons z2 z3 => cases z3 with | cons z3 z4 => cases z4 with
    | cons z4 z5 => cases z5 with | cons z5 z6 => cases z6 with | nil =>
    have hpt : ∀ t ∈ triples6,
        r3r3F3 (Vec.interCount (tripleMask t)
          (.cons z0 (.cons z1 (.cons z2 (.cons z3 (.cons z4 (.cons z5 .nil))))))) *
        r3r3F3 (Vec.interCount (tripleCompMask t)
          (.cons z0 (.cons z1 (.cons z2 (.cons z3 (.cons z4 (.cons z5 .nil))))))) =
        r3r3F3 (tripleInterBool t (F4.nz z0) (F4.nz z1) (F4.nz z2) (F4.nz z3) (F4.nz z4) (F4.nz z5)) *
        r3r3F3 (tripleCompInterBool t (F4.nz z0) (F4.nz z1) (F4.nz z2) (F4.nz z3) (F4.nz z4) (F4.nz z5)) := by
      intro t _
      have hm : ∀ (m : Bool) (zv : F4),
          (if F4.nz (if m then .one else .zero) && F4.nz zv then 1 else 0) =
          (if m && F4.nz zv then 1 else 0) := by
        intro m zv; cases m <;> cases zv <;> rfl
      simp only [tripleMask, tripleCompMask, mkMask6, Vec.interCount,
                 tripleInterBool, tripleCompInterBool, maskInterBool, hm]
      have ha : ∀ a0 a1 a2 a3 a4 a5 : Nat,
          a0 + (a1 + (a2 + (a3 + (a4 + (a5 + 0))))) = a0 + a1 + a2 + a3 + a4 + a5 := by omega
      rw [ha, ha]
    rw [sumInt_congr triples6 _ _ hpt, r3r3_bool_sum]
    simp only [Vec.wt, boolWt6]
    have ha : ∀ a0 a1 a2 a3 a4 a5 : Nat,
        a0 + (a1 + (a2 + (a3 + (a4 + (a5 + 0))))) = a0 + a1 + a2 + a3 + a4 + a5 := by omega
    rw [ha]
  rw [hrhs, sum_pair_by_dist C (fun i => 576 * r3r3Coeff i)] at hsum
  have h0 := distCount_zero C hNodup
  have h1 := distCount_eq_zero_of_minDist C hDist 1 (by omega) (by omega)
  have h2 := distCount_eq_zero_of_minDist C hDist 2 (by omega) (by omega)
  have hlen : (triples6.length : Int) = 20 := rfl
  have hpow : (3 : Int) ^ 6 = 729 := rfl
  simp only [r3r3Coeff, hlen, hpow] at hsum
  omega

/-! ### 7.4 Subspace `P3` (2D zero-sum parity on 3 coordinates, 16 cosets) -/

def pairMask (i j : Fin 6) : Vec 6 :=
  let mem (p : Fin 6) : Bool := (p == i) || (p == j)
  mkMask6 (mem 0) (mem 1) (mem 2) (mem 3) (mem 4) (mem 5)

def p3F3 (bi bj bk : Bool) : Int :=
  if !bi && !bj && !bk then 11664
  else if bi && bj && bk then 1296
  else 0

def p3Coeff (w : Nat) : Int :=
  match w with
  | 0 => 90 | 1 => 45 | 2 => 18 | 3 => 5 | 4 => 2 | 5 => 5 | _ => 10

theorem get6_nz_eq_getBool6 (z0 z1 z2 z3 z4 z5 : F4) (i : Fin 6) :
    F4.nz (get6 (.cons z0 (.cons z1 (.cons z2 (.cons z3 (.cons z4 (.cons z5 .nil)))))) i) =
    getBool6 (F4.nz z0) (F4.nz z1) (F4.nz z2) (F4.nz z3) (F4.nz z4) (F4.nz z5) i := by
  match i with
  | ⟨0, _⟩ => rfl
  | ⟨1, _⟩ => rfl
  | ⟨2, _⟩ => rfl
  | ⟨3, _⟩ => rfl
  | ⟨4, _⟩ => rfl
  | ⟨5, _⟩ => rfl

theorem p3_single_scaling (t : Fin 6 × Fin 6 × Fin 6) (ht : t ∈ triples6) (z : Vec 6) :
    Vec.sumScaling 6 (fun α => sumInt Vec.pairsF4 (fun p =>
      Vec.chi (Vec.add (Vec.smul p.1 (Vec.scale α (pairMask t.1 t.2.1)))
                       (Vec.smul p.2 (Vec.scale α (pairMask t.1 t.2.2)))) z)) =
    p3F3 (F4.nz (get6 z t.1)) (F4.nz (get6 z t.2.1)) (F4.nz (get6 z t.2.2)) := by
  have hswap : Vec.sumScaling 6 (fun α => sumInt Vec.pairsF4 (fun p =>
      Vec.chi (Vec.add (Vec.smul p.1 (Vec.scale α (pairMask t.1 t.2.1)))
                       (Vec.smul p.2 (Vec.scale α (pairMask t.1 t.2.2)))) z)) =
      sumInt Vec.pairsF4 (fun p => Vec.sumScaling 6 (fun α =>
        Vec.chi (Vec.scale α (Vec.add (Vec.smul p.1 (pairMask t.1 t.2.1))
                                      (Vec.smul p.2 (pairMask t.1 t.2.2)))) z)) := by
    rw [Vec.sumScaling_swap_list]
    apply sumInt_congr
    intro p _
    exact Vec.sumScaling_congr _ _ (fun α => by rw [Vec.scale_add, Vec.scale_smul, Vec.scale_smul])
  rw [hswap]
  have hterm : ∀ p ∈ Vec.pairsF4,
      Vec.sumScaling 6 (fun α =>
        Vec.chi (Vec.scale α (Vec.add (Vec.smul p.1 (pairMask t.1 t.2.1))
                                      (Vec.smul p.2 (pairMask t.1 t.2.2)))) z) =
      (3 : Int) ^ (6 - ((if F4.nz (F4.add p.1 p.2) && F4.nz (get6 z t.1) then 1 else 0) +
                        (if F4.nz p.1 && F4.nz (get6 z t.2.1) then 1 else 0) +
                        (if F4.nz p.2 && F4.nz (get6 z t.2.2) then 1 else 0))) *
      (-1 : Int) ^ ((if F4.nz (F4.add p.1 p.2) && F4.nz (get6 z t.1) then 1 else 0) +
                    (if F4.nz p.1 && F4.nz (get6 z t.2.1) then 1 else 0) +
                    (if F4.nz p.2 && F4.nz (get6 z t.2.2) then 1 else 0)) := by
    intro p _
    rw [Vec.sum_scaling_chi]
    have hic : Vec.interCount (Vec.add (Vec.smul p.1 (pairMask t.1 t.2.1))
                                       (Vec.smul p.2 (pairMask t.1 t.2.2))) z =
        (if F4.nz (F4.add p.1 p.2) && F4.nz (get6 z t.1) then 1 else 0) +
        (if F4.nz p.1 && F4.nz (get6 z t.2.1) then 1 else 0) +
        (if F4.nz p.2 && F4.nz (get6 z t.2.2) then 1 else 0) := by
      cases z with | cons z0 z1 => cases z1 with | cons z1 z2 => cases z2 with
      | cons z2 z3 => cases z3 with | cons z3 z4 => cases z4 with
      | cons z4 z5 => cases z5 with | cons z5 z6 => cases z6 with | nil =>
      unfold triples6 at ht
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
      rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
                     rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      · simp [pairMask, mkMask6, Vec.smul, Vec.add, Vec.interCount,
              get6_0, get6_1, get6_2, get6_3, get6_4, get6_5,
              F4.mul_one, F4.mul_zero, F4.add_zero, F4.zero_add, F4.nz_zero]
        omega
    rw [hic]
  rw [sumInt_congr Vec.pairsF4 _ _ hterm]
  cases F4.nz (get6 z t.1) <;> cases F4.nz (get6 z t.2.1) <;> cases F4.nz (get6 z t.2.2) <;> decide

theorem p3_bool_sum (b0 b1 b2 b3 b4 b5 : Bool) :
    sumInt triples6 (fun t =>
      p3F3 (getBool6 b0 b1 b2 b3 b4 b5 t.1)
           (getBool6 b0 b1 b2 b3 b4 b5 t.2.1)
           (getBool6 b0 b1 b2 b3 b4 b5 t.2.2)) =
    2592 * p3Coeff (boolWt6 b0 b1 b2 b3 b4 b5) := by
  cases b0 <;> cases b1 <;> cases b2 <;> cases b3 <;> cases b4 <;> cases b5 <;> rfl

theorem p3_collision_ineq (C : List (Vec 6)) (hNodup : C.Nodup)
    (hDist : ∀ x ∈ C, ∀ y ∈ C, x ≠ y → Vec.dist x y ≥ 3) :
    90 * (cosetLB C.length 16 : Int) ≤
      90 * (C.length : Int) + 5 * distCount C 3 + 2 * distCount C 4 +
      5 * distCount C 5 + 10 * distCount C 6 := by
  have hsingle : ∀ t ∈ triples6,
      (3 : Int) ^ 6 * (16 * (cosetLB C.length 16 : Int)) ≤
        sumInt C (fun x => sumInt C (fun y =>
          p3F3 (F4.nz (get6 (Vec.add x y) t.1))
               (F4.nz (get6 (Vec.add x y) t.2.1))
               (F4.nz (get6 (Vec.add x y) t.2.2)))) := by
    intro t ht
    have hle := Vec.sumScaling_le 6
      (fun _ => 16 * (cosetLB C.length 16 : Int))
      (fun α => sumInt C (fun x => sumInt C (fun y =>
        sumInt Vec.pairsF4 (fun p =>
          Vec.chi (Vec.add (Vec.smul p.1 (Vec.scale α (pairMask t.1 t.2.1)))
                           (Vec.smul p.2 (Vec.scale α (pairMask t.1 t.2.2)))) (Vec.add x y)))))
      (fun α => Vec.two_row_coset_ineq (Vec.scale α (pairMask t.1 t.2.1))
                                       (Vec.scale α (pairMask t.1 t.2.2)) C)
    rw [Vec.sumScaling_const, Vec.sumScaling_swap_list] at hle
    have hrhs : sumInt C (fun x => Vec.sumScaling 6 (fun α => sumInt C (fun y =>
        sumInt Vec.pairsF4 (fun p =>
          Vec.chi (Vec.add (Vec.smul p.1 (Vec.scale α (pairMask t.1 t.2.1)))
                           (Vec.smul p.2 (Vec.scale α (pairMask t.1 t.2.2)))) (Vec.add x y))))) =
        sumInt C (fun x => sumInt C (fun y =>
          p3F3 (F4.nz (get6 (Vec.add x y) t.1))
               (F4.nz (get6 (Vec.add x y) t.2.1))
               (F4.nz (get6 (Vec.add x y) t.2.2)))) := by
      apply sumInt_congr
      intro x _
      rw [Vec.sumScaling_swap_list]
      apply sumInt_congr
      intro y _
      exact p3_single_scaling t ht (Vec.add x y)
    rw [hrhs] at hle
    exact hle
  have hsum := sumInt_le triples6
    (fun _ => (3 : Int) ^ 6 * (16 * (cosetLB C.length 16 : Int)))
    (fun t => sumInt C (fun x => sumInt C (fun y =>
      p3F3 (F4.nz (get6 (Vec.add x y) t.1))
           (F4.nz (get6 (Vec.add x y) t.2.1))
           (F4.nz (get6 (Vec.add x y) t.2.2)))))
    hsingle
  rw [sumInt_const, sumInt_swap] at hsum
  have hrhs : sumInt C (fun x => sumInt triples6 (fun t => sumInt C (fun y =>
      p3F3 (F4.nz (get6 (Vec.add x y) t.1))
           (F4.nz (get6 (Vec.add x y) t.2.1))
           (F4.nz (get6 (Vec.add x y) t.2.2))))) =
      sumInt C (fun x => sumInt C (fun y => 2592 * p3Coeff (Vec.dist x y))) := by
    apply sumInt_congr
    intro x _
    rw [sumInt_swap]
    apply sumInt_congr
    intro y _
    generalize hz : Vec.add x y = z
    have hdist : Vec.dist x y = Vec.wt z := by rw [Vec.dist, hz]
    rw [hdist]
    cases z with | cons z0 z1 => cases z1 with | cons z1 z2 => cases z2 with
    | cons z2 z3 => cases z3 with | cons z3 z4 => cases z4 with
    | cons z4 z5 => cases z5 with | cons z5 z6 => cases z6 with | nil =>
    have hpt : ∀ t ∈ triples6,
        p3F3 (F4.nz (get6 (.cons z0 (.cons z1 (.cons z2 (.cons z3 (.cons z4 (.cons z5 .nil)))))) t.1))
             (F4.nz (get6 (.cons z0 (.cons z1 (.cons z2 (.cons z3 (.cons z4 (.cons z5 .nil)))))) t.2.1))
             (F4.nz (get6 (.cons z0 (.cons z1 (.cons z2 (.cons z3 (.cons z4 (.cons z5 .nil)))))) t.2.2)) =
        p3F3 (getBool6 (F4.nz z0) (F4.nz z1) (F4.nz z2) (F4.nz z3) (F4.nz z4) (F4.nz z5) t.1)
             (getBool6 (F4.nz z0) (F4.nz z1) (F4.nz z2) (F4.nz z3) (F4.nz z4) (F4.nz z5) t.2.1)
             (getBool6 (F4.nz z0) (F4.nz z1) (F4.nz z2) (F4.nz z3) (F4.nz z4) (F4.nz z5) t.2.2) := by
      intro t _
      rw [get6_nz_eq_getBool6, get6_nz_eq_getBool6, get6_nz_eq_getBool6]
    rw [sumInt_congr triples6 _ _ hpt, p3_bool_sum]
    simp only [Vec.wt, boolWt6]
    have ha : ∀ a0 a1 a2 a3 a4 a5 : Nat,
        a0 + (a1 + (a2 + (a3 + (a4 + (a5 + 0))))) = a0 + a1 + a2 + a3 + a4 + a5 := by omega
    rw [ha]
  rw [hrhs, sum_pair_by_dist C (fun i => 2592 * p3Coeff i)] at hsum
  have h0 := distCount_zero C hNodup
  have h1 := distCount_eq_zero_of_minDist C hDist 1 (by omega) (by omega)
  have h2 := distCount_eq_zero_of_minDist C hDist 2 (by omega) (by omega)
  have hlen : (triples6.length : Int) = 20 := rfl
  have hpow : (3 : Int) ^ 6 = 729 := rfl
  simp only [p3Coeff, hlen, hpow] at hsum
  omega

/-! ## Section 8: Closed Headline Upper Bounds on Arbitrary Quaternary Codes C ⊆ F_4^6 -/

theorem nodup_take {α : Type} (n : Nat) (xs : List α) (h : xs.Nodup) :
    (xs.take n).Nodup := by
  induction xs generalizing n with
  | nil => simp
  | cons a tl ih =>
    cases n with
    | zero => simp
    | succ m =>
      rw [List.take_succ_cons, List.nodup_cons]
      rw [List.nodup_cons] at h
      exact ⟨fun hmem => h.1 (List.mem_of_mem_take hmem), ih m h.2⟩

theorem nodup_map_inj {α β : Type} (f : α → β) (hf : ∀ x y, f x = f y → x = y)
    (xs : List α) (h : xs.Nodup) : (xs.map f).Nodup := by
  induction xs with
  | nil => simp
  | cons a tl ih =>
    rw [List.map_cons, List.nodup_cons]
    rw [List.nodup_cons] at h
    refine ⟨?_, ih h.2⟩
    intro hmem
    rcases List.mem_map.mp hmem with ⟨y, hy, hfy⟩
    exact h.1 (hf y a hfy ▸ hy)

theorem vec6_delsarte_lp_le_179 (C : List (Vec 6)) (hNodup : C.Nodup)
    (hDist : ∀ x ∈ C, ∀ y ∈ C, x ≠ y → Vec.dist x y ≥ 3) :
    C.length ≤ 179 := by
  have hk1 := delsarte_n6_ineq C hNodup hDist 1 (by omega)
  have hk2 := delsarte_n6_ineq C hNodup hDist 2 (by omega)
  have hk3 := delsarte_n6_ineq C hNodup hDist 3 (by omega)
  have hk6 := delsarte_n6_ineq C hNodup hDist 6 (by omega)
  have hsum := distCount_sum_ge3 C hNodup hDist
  have hv10 : qKrawtchouk 6 4 1 0 = 18 := by decide
  have hv13 : qKrawtchouk 6 4 1 3 = 6 := by decide
  have hv14 : qKrawtchouk 6 4 1 4 = 2 := by decide
  have hv15 : qKrawtchouk 6 4 1 5 = -2 := by decide
  have hv16 : qKrawtchouk 6 4 1 6 = -6 := by decide
  have hv20 : qKrawtchouk 6 4 2 0 = 135 := by decide
  have hv23 : qKrawtchouk 6 4 2 3 = 3 := by decide
  have hv24 : qKrawtchouk 6 4 2 4 = -9 := by decide
  have hv25 : qKrawtchouk 6 4 2 5 = -5 := by decide
  have hv26 : qKrawtchouk 6 4 2 6 = 15 := by decide
  have hv30 : qKrawtchouk 6 4 3 0 = 540 := by decide
  have hv33 : qKrawtchouk 6 4 3 3 = -28 := by decide
  have hv34 : qKrawtchouk 6 4 3 4 = -4 := by decide
  have hv35 : qKrawtchouk 6 4 3 5 = 20 := by decide
  have hv36 : qKrawtchouk 6 4 3 6 = -20 := by decide
  have hv60 : qKrawtchouk 6 4 6 0 = 729 := by decide
  have hv63 : qKrawtchouk 6 4 6 3 = -27 := by decide
  have hv64 : qKrawtchouk 6 4 6 4 = 9 := by decide
  have hv65 : qKrawtchouk 6 4 6 5 = -3 := by decide
  have hv66 : qKrawtchouk 6 4 6 6 = 1 := by decide
  rw [hv10, hv13, hv14, hv15, hv16] at hk1
  rw [hv20, hv23, hv24, hv25, hv26] at hk2
  rw [hv30, hv33, hv34, hv35, hv36] at hk3
  rw [hv60, hv63, hv64, hv65, hv66] at hk6
  have hcomb : 10 * ((C.length : Int) * (C.length : Int)) ≤ 1792 * (C.length : Int) := by
    omega
  by_cases hle : C.length ≤ 179
  · exact hle
  · have hsq : 180 * (C.length : Int) ≤ (C.length : Int) * (C.length : Int) :=
      Int.mul_le_mul_of_nonneg_right (by omega) (by omega)
    omega

theorem vec6_a4_6_3_ne_174 (C : List (Vec 6)) (hNodup : C.Nodup)
    (hDist : ∀ x ∈ C, ∀ y ∈ C, x ≠ y → Vec.dist x y ≥ 3)
    (hLen : C.length = 174) : False := by
  have hk2 := delsarte_n6_ineq C hNodup hDist 2 (by omega)
  have hk3 := delsarte_n6_ineq C hNodup hDist 3 (by omega)
  have hk6 := delsarte_n6_ineq C hNodup hDist 6 (by omega)
  have hsum := distCount_sum_ge3 C hNodup hDist
  have hcoord := coord3_collision_ineq C hNodup hDist
  have hv20 : qKrawtchouk 6 4 2 0 = 135 := by decide
  have hv23 : qKrawtchouk 6 4 2 3 = 3 := by decide
  have hv24 : qKrawtchouk 6 4 2 4 = -9 := by decide
  have hv25 : qKrawtchouk 6 4 2 5 = -5 := by decide
  have hv26 : qKrawtchouk 6 4 2 6 = 15 := by decide
  have hv30 : qKrawtchouk 6 4 3 0 = 540 := by decide
  have hv33 : qKrawtchouk 6 4 3 3 = -28 := by decide
  have hv34 : qKrawtchouk 6 4 3 4 = -4 := by decide
  have hv35 : qKrawtchouk 6 4 3 5 = 20 := by decide
  have hv36 : qKrawtchouk 6 4 3 6 = -20 := by decide
  have hv60 : qKrawtchouk 6 4 6 0 = 729 := by decide
  have hv63 : qKrawtchouk 6 4 6 3 = -27 := by decide
  have hv64 : qKrawtchouk 6 4 6 4 = 9 := by decide
  have hv65 : qKrawtchouk 6 4 6 5 = -3 := by decide
  have hv66 : qKrawtchouk 6 4 6 6 = 1 := by decide
  rw [hv20, hv23, hv24, hv25, hv26] at hk2
  rw [hv30, hv33, hv34, hv35, hv36] at hk3
  rw [hv60, hv63, hv64, hv65, hv66] at hk6
  rw [hLen] at hk2 hk3 hk6 hsum hcoord
  have hlb64 : cosetLB 174 64 = 486 := by decide
  rw [hlb64] at hcoord
  omega

theorem vec6_a4_6_3_ne_173 (C : List (Vec 6)) (hNodup : C.Nodup)
    (hDist : ∀ x ∈ C, ∀ y ∈ C, x ≠ y → Vec.dist x y ≥ 3)
    (hLen : C.length = 173) : False := by
  have hsum := distCount_sum_ge3 C hNodup hDist
  have hcoord := coord3_collision_ineq C hNodup hDist
  have hr6 := r6_collision_ineq C hNodup hDist
  have hr3r3 := r3r3_collision_ineq C hNodup hDist
  have hp3 := p3_collision_ineq C hNodup hDist
  have hb3 := distCount_nonneg C 3
  have hb4 := distCount_nonneg C 4
  have hb5 := distCount_nonneg C 5
  have hb6 := distCount_nonneg C 6
  rw [hLen] at hsum hcoord hr6 hr3r3 hp3
  have hlb64 : cosetLB 173 64 = 481 := by decide
  have hlb16 : cosetLB 173 16 = 1873 := by decide
  have hlb4  : cosetLB 173 4  = 7483 := by decide
  rw [hlb64] at hcoord
  rw [hlb4] at hr6
  rw [hlb16] at hr3r3 hp3
  omega

/-- Classical Delsarte LP upper bound `A_4(6, 3) ≤ 179` (`896/5 = 179.2`),
    proved from first principles for any arbitrary quaternary code `C ⊆ F_4^6`. -/
theorem delsarte_lp_a4_6_3_le_179 (C : List Word6) (hNodup : C.Nodup)
    (hDist : ∀ x ∈ C, ∀ y ∈ C, x ≠ y → hammingDist x y ≥ 3) :
    C.length ≤ 179 := by
  let V := C.map toVec6
  have hVnodup : V.Nodup := nodup_map_inj toVec6 toVec6_inj C hNodup
  have hVdist : ∀ x ∈ V, ∀ y ∈ V, x ≠ y → Vec.dist x y ≥ 3 := by
    intro x hx y hy hxy
    rcases List.mem_map.mp hx with ⟨a, ha, rfl⟩
    rcases List.mem_map.mp hy with ⟨b, hb, rfl⟩
    have hab : a ≠ b := fun h => hxy (congrArg toVec6 h)
    rw [dist_toVec6]
    exact hDist a ha b hb hab
  have hlen : V.length = C.length := List.length_map toVec6
  rw [← hlen]
  exact vec6_delsarte_lp_le_179 V hVnodup hVdist

/-- 4-line Krawtchouk + coordinate-triple upper bound `A_4(6, 3) ≤ 173`,
    beating Brouwer's published `176` by 3 via `3*K_2 + 2*K_3 + 5*K_6` and `COORD_s=3`. -/
theorem a4_6_3_le_173 (C : List Word6) (hNodup : C.Nodup)
    (hDist : ∀ x ∈ C, ∀ y ∈ C, x ≠ y → hammingDist x y ≥ 3) :
    C.length ≤ 173 := by
  by_cases hle : C.length ≤ 173
  · exact hle
  · let C' := C.take 174
    have hNodup' : C'.Nodup := nodup_take 174 C hNodup
    have hDist' : ∀ x ∈ C', ∀ y ∈ C', x ≠ y → hammingDist x y ≥ 3 :=
      fun x hx y hy hxy => hDist x (List.mem_of_mem_take hx) y (List.mem_of_mem_take hy) hxy
    have hLen' : C'.length = 174 := by
      rw [List.length_take]
      omega
    let V := C'.map toVec6
    have hVnodup : V.Nodup := nodup_map_inj toVec6 toVec6_inj C' hNodup'
    have hVdist : ∀ x ∈ V, ∀ y ∈ V, x ≠ y → Vec.dist x y ≥ 3 := by
      intro x hx y hy hxy
      rcases List.mem_map.mp hx with ⟨a, ha, rfl⟩
      rcases List.mem_map.mp hy with ⟨b, hb, rfl⟩
      have hab : a ≠ b := fun h => hxy (congrArg toVec6 h)
      rw [dist_toVec6]
      exact hDist' a ha b hb hab
    have hVlen : V.length = 174 := by rw [List.length_map, hLen']
    exact False.elim (vec6_a4_6_3_ne_174 V hVnodup hVdist hVlen)

/-- Sharp general F_4-subspace upper bound `A_4(6, 3) ≤ 172`,
    beating Brouwer's published `176` by 4 via monomial-averaged coset collisions
    on `COORD_s=3`, `R3+R3`, `R6`, and `P3`. -/
theorem a4_6_3_le_172 (C : List Word6) (hNodup : C.Nodup)
    (hDist : ∀ x ∈ C, ∀ y ∈ C, x ≠ y → hammingDist x y ≥ 3) :
    C.length ≤ 172 := by
  by_cases hle : C.length ≤ 172
  · exact hle
  · let C' := C.take 173
    have hNodup' : C'.Nodup := nodup_take 173 C hNodup
    have hDist' : ∀ x ∈ C', ∀ y ∈ C', x ≠ y → hammingDist x y ≥ 3 :=
      fun x hx y hy hxy => hDist x (List.mem_of_mem_take hx) y (List.mem_of_mem_take hy) hxy
    have hLen' : C'.length = 173 := by
      rw [List.length_take]
      omega
    let V := C'.map toVec6
    have hVnodup : V.Nodup := nodup_map_inj toVec6 toVec6_inj C' hNodup'
    have hVdist : ∀ x ∈ V, ∀ y ∈ V, x ≠ y → Vec.dist x y ≥ 3 := by
      intro x hx y hy hxy
      rcases List.mem_map.mp hx with ⟨a, ha, rfl⟩
      rcases List.mem_map.mp hy with ⟨b, hb, rfl⟩
      have hab : a ≠ b := fun h => hxy (congrArg toVec6 h)
      rw [dist_toVec6]
      exact hDist' a ha b hb hab
    have hVlen : V.length = 173 := by rw [List.length_map, hLen']
    exact False.elim (vec6_a4_6_3_ne_173 V hVnodup hVdist hVlen)

/-! ## Section 9: General q-ary Exact-Integer Farkas Certificate Kernel (q = 3, 4, 5) -/

inductive SubspaceBlock : Type where
  | coord (s : Nat)
  | c1 (c : Nat)
  | rep (b : Nat)
  | parity (b : Nat)
  | mds (len dim : Nat)
  | hex63
  deriving DecidableEq, Repr

def polyAdd : List Nat → List Nat → List Nat
  | [],      ys      => ys
  | xs,      []      => xs
  | x :: xs, y :: ys => (x + y) :: polyAdd xs ys

def polyScale (k : Nat) (xs : List Nat) : List Nat :=
  xs.map (fun x => k * x)

def polyMul : List Nat → List Nat → List Nat
  | [],      _  => []
  | x :: xs, ys => polyAdd (polyScale x ys) (0 :: polyMul xs ys)

def polyPow (base : List Nat) : Nat → List Nat
  | 0     => [1]
  | k + 1 => polyMul base (polyPow base k)

def listGetNat (xs : List Nat) (i : Nat) : Nat :=
  match xs, i with
  | [],     _     => 0
  | x :: _, 0     => x
  | _ :: t, k + 1 => listGetNat t k

def padTo (n : Nat) (xs : List Nat) : List Nat :=
  (List.range (n + 1)).map (fun i => listGetNat xs i)

def blockInfo (q : Nat) : SubspaceBlock → Nat × Nat × List Nat
  | .coord s => (s, s, polyPow [1, q - 1] s)
  | .c1 c    => (c, c, polyPow [1, q - 1] c)
  | .rep b   =>
      let we := (List.range (b + 1)).map (fun i =>
        if i = 0 then 1 else if i = b then q - 1 else 0)
      (b, 1, we)
  | .parity b =>
      let we := (List.range (b + 1)).map (fun i =>
        let num := qKrawtchouk b q i 0 + ((q - 1 : Nat) : Int) * qKrawtchouk b q i b
        (num / (q : Int)).toNat)
      (b, b - 1, we)
  | .mds len dim =>
      -- Simplex / MDS [q+1, 2, q]_q constant-weight nonzero enumerator: 1 at wt 0, q^2-1 at wt q
      let we := (List.range (len + 1)).map (fun i =>
        if i = 0 then 1 else if i = q then q * q - 1 else 0)
      (len, dim, we)
  | .hex63 =>
      -- [6, 3, 4]_4 Hermitian self-dual hexacode weight enumerator
      (6, 3, [1, 0, 0, 0, 45, 0, 18])

def subspaceBuild (q n : Nat) (blocks : List SubspaceBlock) : Nat × Nat × List Nat :=
  let step := blocks.foldl (fun (acc : Nat × Nat × List Nat) blk =>
    let (len, dim, we) := acc
    let (bl, bd, bwe) := blockInfo q blk
    (len + bl, dim + bd, polyMul we bwe)) (0, 0, [1])
  (step.1, step.2.1, padTo n step.2.2)

def macWilliamsNum (q n : Nat) (weW : List Nat) (i : Nat) : Int :=
  sumInt (List.range (n + 1)) (fun j => (listGetNat weW j : Int) * qKrawtchouk n q i j)

def macWilliamsDual (q n dim_t : Nat) (weW : List Nat) (i : Nat) : Nat :=
  (macWilliamsNum q n weW i / ((q ^ dim_t : Nat) : Int)).toNat

def blockWellFormed (q : Nat) : SubspaceBlock → Bool
  | .coord s     => decide (1 ≤ s)
  | .c1 c        => decide (1 ≤ c)
  | .rep b       => decide (2 ≤ b)
  | .parity b    => decide (2 ≤ b)
  | .mds len dim => decide (len = q + 1 ∧ dim = 2 ∧ (q = 3 ∨ q = 4 ∨ q = 5))
  | .hex63       => decide (q = 4)

def subspaceValid (q n : Nat) (blocks : List SubspaceBlock) : Bool :=
  let (totLen, dim_t, weW) := subspaceBuild q n blocks
  let sz : Int := ((q ^ dim_t : Nat) : Int)
  decide (totLen ≤ n) &&
  blocks.all (blockWellFormed q) &&
  decide (weW.sum = q ^ dim_t) &&
  decide (0 < sz) &&
  (List.range (n + 1)).all (fun i =>
    let num := macWilliamsNum q n weW i
    decide (0 ≤ num ∧ num % sz = 0)) &&
  decide (macWilliamsDual q n dim_t weW 0 = 1)

def hammingSphereSize (q n i : Nat) : Nat :=
  binom n i * (q - 1) ^ i

def hammingSphereLCM (q n : Nat) : Nat :=
  (List.range (n + 1)).foldl (fun acc i => Nat.lcm acc (hammingSphereSize q n i)) 1

def capUB (n s M U : Nat) : Int :=
  (binom n s : Int) * ((((M / U) * (U * U) + (M % U) * (M % U)) : Nat) : Int)

/-- Distance distribution of any (linear or nonlinear) q-ary code of length n,
    minimum Hamming distance at least d, and size M satisfying Delsarte Krawtchouk
    positivity and monomial-averaged F_q-subspace coset-collision bounds. -/
structure QaryCodeDist (q n d M : Nat) where
  B        : Nat → Nat
  hB0      : B 0 = M
  hMinDist : ∀ i, 1 ≤ i → i < d → B i = 0
  hSum     : sumInt (List.range (n + 1)) (fun i => (B i : Int)) = (M : Int) * (M : Int)
  hKraw    : ∀ k, 1 ≤ k → k ≤ n →
    0 ≤ sumInt (List.range (n + 1)) (fun i => (B i : Int) * qKrawtchouk n q k i)
  hSubspace : ∀ (blocks : List SubspaceBlock), subspaceValid q n blocks = true →
    let (_, dim_t, weW) := subspaceBuild q n blocks
    let D := hammingSphereLCM q n
    (D : Int) * (cosetLB M (q ^ dim_t) : Int) ≤
      sumInt (List.range (n + 1)) (fun i =>
        (B i : Int) * ((macWilliamsDual q n dim_t weW i : Int) *
          ((D / hammingSphereSize q n i : Nat) : Int)))

/-- Explicit shortened-code capacity assumption (invoked ONLY by the 3 CAP bounds). -/
def CapHolds (n M : Nat) (B : Nat → Nat) (s U : Nat) : Prop :=
  sumInt (List.range (n + 1)) (fun i => (B i : Int) * (binom (n - i) s : Int)) ≤ capUB n s M U

inductive FarkasIneq : Type where
  | kraw (k : Nat) (y : Nat)
  | subspace (blocks : List SubspaceBlock) (y : Nat)
  | cap (s U : Nat) (y : Nat)
  deriving DecidableEq, Repr

structure FarkasCert where
  q        : Nat
  n        : Nat
  d        : Nat
  refutedM : Nat
  uEqNum   : Int
  uEqDen   : Nat
  ineqs    : List FarkasIneq
  deriving DecidableEq, Repr

def ineqCoeffScaled (q n D : Nat) (i : Nat) : FarkasIneq → Int
  | .kraw k y =>
      (y : Int) * (-qKrawtchouk n q k i) * (D : Int)
  | .subspace blocks y =>
      let (_, dim_t, weW) := subspaceBuild q n blocks
      (y : Int) * (-(macWilliamsDual q n dim_t weW i : Int)) *
        ((D / hammingSphereSize q n i : Nat) : Int)
  | .cap s _ y =>
      (y : Int) * (binom (n - i) s : Int) * (D : Int)

def ineqRHSScaled (q n M : Nat) : FarkasIneq → Int
  | .kraw k y =>
      (y : Int) * (qKrawtchouk n q k 0 * (M : Int))
  | .subspace blocks y =>
      let (_, dim_t, _) := subspaceBuild q n blocks
      (y : Int) * ((M : Int) - (cosetLB M (q ^ dim_t) : Int))
  | .cap s U y =>
      (y : Int) * (capUB n s M U - (binom n s : Int) * (M : Int))

def ineqValid (q n M : Nat) : FarkasIneq → Bool
  | .kraw k y          => decide (0 < y ∧ 1 ≤ k ∧ k ≤ n)
  | .subspace blocks y => decide (0 < y) && subspaceValid q n blocks
  | .cap s U y         => decide (0 < y ∧ s ≤ n ∧ 0 < U ∧ U < M)

def certVarCoeff (cert : FarkasCert) (D i : Nat) : Int :=
  cert.uEqNum * (D : Int) +
    (cert.uEqDen : Int) * sumInt cert.ineqs (fun iq => ineqCoeffScaled cert.q cert.n D i iq)

def certRHS (cert : FarkasCert) : Int :=
  cert.uEqNum * ((cert.refutedM : Int) * (cert.refutedM : Int) - (cert.refutedM : Int)) +
    (cert.uEqDen : Int) * sumInt cert.ineqs (fun iq => ineqRHSScaled cert.q cert.n cert.refutedM iq)

def checkCert (cert : FarkasCert) : Bool :=
  let D := hammingSphereLCM cert.q cert.n
  decide (2 ≤ cert.q ∧ 1 ≤ cert.d ∧ cert.d ≤ cert.n ∧ 0 < cert.uEqDen ∧ 0 < D) &&
  cert.ineqs.all (ineqValid cert.q cert.n cert.refutedM) &&
  (List.range (cert.n + 1)).all (fun i =>
    if cert.d ≤ i then decide (0 ≤ certVarCoeff cert D i) else true) &&
  decide (certRHS cert < 0)

def AllCapsHold (n M : Nat) (B : Nat → Nat) : List FarkasIneq → Prop
  | []                  => True
  | .cap s U _ :: rest  => CapHolds n M B s U ∧ AllCapsHold n M B rest
  | _ :: rest           => AllCapsHold n M B rest

theorem sumInt_range_split0 (n : Nat) (f : Nat → Int) :
    sumInt (List.range (n + 1)) f = f 0 + sumInt (List.range n) (fun j => f (j + 1)) := by
  induction n with
  | zero => simp [sumInt]
  | succ m ih =>
    rw [List.range_succ, sumInt_append, ih, List.range_succ, sumInt_append]
    simp only [sumInt_cons, sumInt_nil]
    omega

theorem sumInt_B_zero_lt_d (n d : Nat) (B : Nat → Nat) (f : Nat → Int)
    (hd : 1 ≤ d)
    (hMin : ∀ i, 1 ≤ i → i < d → B i = 0) :
    sumInt (List.range (n + 1)) (fun i => (B i : Int) * f i) =
      (B 0 : Int) * f 0 +
      sumInt (List.range (n + 1)) (fun i => if d ≤ i then (B i : Int) * f i else 0) := by
  have hpt : ∀ i ∈ List.range (n + 1),
      (B i : Int) * f i =
        (if i = 0 then (B 0 : Int) * f 0 else 0) +
        (if d ≤ i then (B i : Int) * f i else 0) := by
    intro i _
    by_cases h0 : i = 0
    · subst h0
      have hnd : ¬ (d ≤ 0) := by omega
      simp [hnd]
    · by_cases hdi : d ≤ i
      · simp [h0, hdi]
      · have hbi : B i = 0 := hMin i (by omega) (by omega)
        simp [h0, hdi, hbi]
  rw [sumInt_congr (List.range (n + 1)) _ _ hpt, sumInt_add]
  have hfirst : sumInt (List.range (n + 1)) (fun i => if i = 0 then (B 0 : Int) * f 0 else 0) =
      (B 0 : Int) * f 0 := by
    rw [sumInt_range_split0]
    have hrest : sumInt (List.range n) (fun j => if j + 1 = 0 then (B 0 : Int) * f 0 else 0) = 0 := by
      rw [sumInt_congr (List.range n) _ (fun _ => 0) (fun j _ => by simp)]
      rw [sumInt_const]; omega
    rw [hrest]; simp
  rw [hfirst]

theorem ineq_bound_holds (q n d M : Nat) (hCode : QaryCodeDist q n d M)
    (hd : 1 ≤ d) (D : Nat) (hD : D = hammingSphereLCM q n)
    (iq : FarkasIneq) (hVal : ineqValid q n M iq = true)
    (hCap : match iq with | .cap s U _ => CapHolds n M hCode.B s U | _ => True) :
    sumInt (List.range (n + 1)) (fun i => if d ≤ i then (hCode.B i : Int) * ineqCoeffScaled q n D i iq else 0) ≤
      (D : Int) * ineqRHSScaled q n M iq := by
  cases iq with
  | kraw k y =>
    simp only [ineqValid, decide_eq_true_eq] at hVal
    have hk := hCode.hKraw k hVal.2.1 hVal.2.2
    rw [sumInt_B_zero_lt_d n d hCode.B (fun i => qKrawtchouk n q k i) hd hCode.hMinDist, hCode.hB0] at hk
    have hneg : sumInt (List.range (n + 1)) (fun i => if d ≤ i then (hCode.B i : Int) * (-qKrawtchouk n q k i) else 0) ≤
        (M : Int) * qKrawtchouk n q k 0 := by
      have h1 : sumInt (List.range (n + 1)) (fun i => if d ≤ i then (hCode.B i : Int) * (-qKrawtchouk n q k i) else 0) =
          -(sumInt (List.range (n + 1)) (fun i => if d ≤ i then (hCode.B i : Int) * qKrawtchouk n q k i else 0)) := by
        rw [← Int.neg_one_mul, ← sumInt_mul_left]
        apply sumInt_congr; intro i _
        by_cases hdi : d ≤ i <;> simp [hdi, Int.mul_neg]
      omega
    have hmul : ((y : Int) * (D : Int)) *
        sumInt (List.range (n + 1)) (fun i => if d ≤ i then (hCode.B i : Int) * (-qKrawtchouk n q k i) else 0) ≤
        ((y : Int) * (D : Int)) * ((M : Int) * qKrawtchouk n q k 0) :=
      Int.mul_le_mul_of_nonneg_left hneg (Int.mul_nonneg (by omega) (by omega))
    have hlhs : sumInt (List.range (n + 1)) (fun i => if d ≤ i then (hCode.B i : Int) * ineqCoeffScaled q n D i (.kraw k y) else 0) =
        ((y : Int) * (D : Int)) *
          sumInt (List.range (n + 1)) (fun i => if d ≤ i then (hCode.B i : Int) * (-qKrawtchouk n q k i) else 0) := by
      rw [← sumInt_mul_left]
      apply sumInt_congr; intro i _
      by_cases hdi : d ≤ i
      · simp only [hdi, ↓reduceIte, ineqCoeffScaled]
        rw [Int.mul_assoc, Int.mul_comm (-qKrawtchouk n q k i) (D : Int),
            ← Int.mul_assoc (y : Int) (D : Int),
            Int.mul_comm (hCode.B i : Int) ((y : Int) * (D : Int) * (-qKrawtchouk n q k i)),
            Int.mul_assoc ((y : Int) * (D : Int)), Int.mul_comm (-qKrawtchouk n q k i) (hCode.B i : Int)]
      · simp [hdi]
    have hrhs : ((y : Int) * (D : Int)) * ((M : Int) * qKrawtchouk n q k 0) =
        (D : Int) * ineqRHSScaled q n M (.kraw k y) := by
      simp only [ineqRHSScaled]
      rw [Int.mul_comm (y : Int) (D : Int), Int.mul_assoc, Int.mul_comm (M : Int) (qKrawtchouk n q k 0)]
    omega
  | subspace blocks y =>
    simp only [ineqValid, Bool.and_eq_true, decide_eq_true_eq] at hVal
    have hsub := hCode.hSubspace blocks hVal.2
    rw [← hD] at hsub
    generalize hsb : subspaceBuild q n blocks = sb at hsub ⊢
    rcases sb with ⟨totLen, dim_t, weW⟩
    simp only at hsub ⊢
    have hw0 : macWilliamsDual q n dim_t weW 0 = 1 := by
      have hv := hVal.2
      unfold subspaceValid at hv
      rw [hsb] at hv
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hv
      exact hv.2
    have hsp0 : hammingSphereSize q n 0 = 1 := by
      simp [hammingSphereSize, binom]
    rw [sumInt_B_zero_lt_d n d hCode.B
        (fun i => (macWilliamsDual q n dim_t weW i : Int) * ((D / hammingSphereSize q n i : Nat) : Int))
        hd hCode.hMinDist, hCode.hB0, hw0, hsp0, Nat.div_one, Int.natCast_one, Int.one_mul] at hsub
    have hneg : sumInt (List.range (n + 1)) (fun i => if d ≤ i then
          (hCode.B i : Int) * ((-(macWilliamsDual q n dim_t weW i : Int)) * ((D / hammingSphereSize q n i : Nat) : Int)) else 0) ≤
        (D : Int) * ((M : Int) - (cosetLB M (q ^ dim_t) : Int)) := by
      have h1 : sumInt (List.range (n + 1)) (fun i => if d ≤ i then
            (hCode.B i : Int) * ((-(macWilliamsDual q n dim_t weW i : Int)) * ((D / hammingSphereSize q n i : Nat) : Int)) else 0) =
          -(sumInt (List.range (n + 1)) (fun i => if d ≤ i then
            (hCode.B i : Int) * ((macWilliamsDual q n dim_t weW i : Int) * ((D / hammingSphereSize q n i : Nat) : Int)) else 0)) := by
        rw [← Int.neg_one_mul, ← sumInt_mul_left]
        apply sumInt_congr; intro i _
        by_cases hdi : d ≤ i
        · simp only [hdi, ↓reduceIte]
          rw [Int.neg_mul, Int.mul_neg, Int.neg_one_mul]
        · simp [hdi]
      have hdm : (D : Int) * ((M : Int) - (cosetLB M (q ^ dim_t) : Int)) =
          (M : Int) * (D : Int) - (D : Int) * (cosetLB M (q ^ dim_t) : Int) := by
        rw [Int.mul_sub, Int.mul_comm (D : Int) (M : Int)]
      omega
    have hmul : (y : Int) * sumInt (List.range (n + 1)) (fun i => if d ≤ i then
          (hCode.B i : Int) * ((-(macWilliamsDual q n dim_t weW i : Int)) * ((D / hammingSphereSize q n i : Nat) : Int)) else 0) ≤
        (y : Int) * ((D : Int) * ((M : Int) - (cosetLB M (q ^ dim_t) : Int))) :=
      Int.mul_le_mul_of_nonneg_left hneg (by omega)
    have hlhs : sumInt (List.range (n + 1)) (fun i => if d ≤ i then (hCode.B i : Int) * ineqCoeffScaled q n D i (.subspace blocks y) else 0) =
        (y : Int) * sumInt (List.range (n + 1)) (fun i => if d ≤ i then
          (hCode.B i : Int) * ((-(macWilliamsDual q n dim_t weW i : Int)) * ((D / hammingSphereSize q n i : Nat) : Int)) else 0) := by
      rw [← sumInt_mul_left]
      apply sumInt_congr; intro i _
      by_cases hdi : d ≤ i
      · simp only [hdi, ↓reduceIte, ineqCoeffScaled, hsb]
        rw [Int.mul_assoc (y : Int), Int.mul_comm (hCode.B i : Int),
            Int.mul_assoc (y : Int), Int.mul_comm (-(macWilliamsDual q n dim_t weW i : Int) * ((D / hammingSphereSize q n i : Nat) : Int))]
      · simp [hdi]
    have hrhs : (y : Int) * ((D : Int) * ((M : Int) - (cosetLB M (q ^ dim_t) : Int))) =
        (D : Int) * ineqRHSScaled q n M (.subspace blocks y) := by
      simp only [ineqRHSScaled, hsb]
      rw [← Int.mul_assoc, Int.mul_comm (y : Int) (D : Int), Int.mul_assoc]
    omega
  | cap s U y =>
    simp only [ineqValid, decide_eq_true_eq] at hVal
    simp only [CapHolds] at hCap
    rw [sumInt_B_zero_lt_d n d hCode.B (fun i => (binom (n - i) s : Int)) hd hCode.hMinDist,
        hCode.hB0, Nat.sub_zero] at hCap
    have hdiff : sumInt (List.range (n + 1)) (fun i => if d ≤ i then (hCode.B i : Int) * (binom (n - i) s : Int) else 0) ≤
        capUB n s M U - (binom n s : Int) * (M : Int) := by
      have hm : (M : Int) * (binom n s : Int) = (binom n s : Int) * (M : Int) := Int.mul_comm _ _
      omega
    have hmul : ((y : Int) * (D : Int)) *
        sumInt (List.range (n + 1)) (fun i => if d ≤ i then (hCode.B i : Int) * (binom (n - i) s : Int) else 0) ≤
        ((y : Int) * (D : Int)) * (capUB n s M U - (binom n s : Int) * (M : Int)) :=
      Int.mul_le_mul_of_nonneg_left hdiff (Int.mul_nonneg (by omega) (by omega))
    have hlhs : sumInt (List.range (n + 1)) (fun i => if d ≤ i then (hCode.B i : Int) * ineqCoeffScaled q n D i (.cap s U y) else 0) =
        ((y : Int) * (D : Int)) *
          sumInt (List.range (n + 1)) (fun i => if d ≤ i then (hCode.B i : Int) * (binom (n - i) s : Int) else 0) := by
      rw [← sumInt_mul_left]
      apply sumInt_congr; intro i _
      by_cases hdi : d ≤ i
      · simp only [hdi, ↓reduceIte, ineqCoeffScaled]
        rw [Int.mul_assoc, Int.mul_comm (binom (n - i) s : Int) (D : Int),
            ← Int.mul_assoc (y : Int) (D : Int),
            Int.mul_comm (hCode.B i : Int) ((y : Int) * (D : Int) * (binom (n - i) s : Int)),
            Int.mul_assoc ((y : Int) * (D : Int)), Int.mul_comm (binom (n - i) s : Int) (hCode.B i : Int)]
      · simp [hdi]
    have hrhs : ((y : Int) * (D : Int)) * (capUB n s M U - (binom n s : Int) * (M : Int)) =
        (D : Int) * ineqRHSScaled q n M (.cap s U y) := by
      simp only [ineqRHSScaled]
      rw [Int.mul_comm (y : Int) (D : Int), Int.mul_assoc]
    omega

theorem sum_ineqs_bound (q n d M : Nat) (hCode : QaryCodeDist q n d M)
    (hd : 1 ≤ d) (D : Nat) (hD : D = hammingSphereLCM q n)
    (ineqs : List FarkasIneq)
    (hVals : ineqs.all (ineqValid q n M) = true)
    (hCaps : AllCapsHold n M hCode.B ineqs) :
    sumInt ineqs (fun iq =>
      sumInt (List.range (n + 1)) (fun i => if d ≤ i then (hCode.B i : Int) * ineqCoeffScaled q n D i iq else 0)) ≤
    (D : Int) * sumInt ineqs (fun iq => ineqRHSScaled q n M iq) := by
  induction ineqs with
  | nil => simp [sumInt]
  | cons iq rest ih =>
    simp only [List.all_cons, Bool.and_eq_true] at hVals
    have hhead : sumInt (List.range (n + 1)) (fun i => if d ≤ i then (hCode.B i : Int) * ineqCoeffScaled q n D i iq else 0) ≤
        (D : Int) * ineqRHSScaled q n M iq := by
      cases iq with
      | kraw k y => exact ineq_bound_holds q n d M hCode hd D hD (.kraw k y) hVals.1 trivial
      | subspace b y => exact ineq_bound_holds q n d M hCode hd D hD (.subspace b y) hVals.1 trivial
      | cap s U y =>
        simp only [AllCapsHold] at hCaps
        exact ineq_bound_holds q n d M hCode hd D hD (.cap s U y) hVals.1 hCaps.1
    have htail_caps : AllCapsHold n M hCode.B rest := by
      cases iq with
      | kraw _ _ => exact hCaps
      | subspace _ _ => exact hCaps
      | cap _ _ _ => exact hCaps.2
    have htail := ih hVals.2 htail_caps
    simp only [sumInt_cons, Int.mul_add]
    omega

/-- Master soundness theorem for the exact-integer q-ary Farkas certificate checker:
    any certificate accepted by `checkCert cert = true` refutes every code of size
    `cert.refutedM` and minimum distance `cert.d` over `F_q^n`. -/
theorem farkas_cert_sound (cert : FarkasCert) (hCheck : checkCert cert = true)
    (hCode : QaryCodeDist cert.q cert.n cert.d cert.refutedM)
    (hCaps : AllCapsHold cert.n cert.refutedM hCode.B cert.ineqs) : False := by
  unfold checkCert at hCheck
  simp only [Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hCheck
  rcases hCheck with ⟨⟨⟨⟨hq2, hd1, hdn, hdenPos, hDpos⟩, hIneqVals⟩, hCoeffNonneg⟩, hRHSneg⟩
  set_option linter.unusedVariables false in
  have hD : hammingSphereLCM cert.q cert.n = hammingSphereLCM cert.q cert.n := rfl
  let D := hammingSphereLCM cert.q cert.n
  have hNonneg : 0 ≤ sumInt (List.range (cert.n + 1)) (fun i =>
      if cert.d ≤ i then (hCode.B i : Int) * certVarCoeff cert D i else 0) := by
    apply sumInt_nonneg
    intro i hi
    by_cases hdi : cert.d ≤ i
    · simp only [hdi, ↓reduceIte]
      have hci := hCoeffNonneg i hi
      simp only [hdi, ↓reduceIte, decide_eq_true_eq] at hci
      exact Int.mul_nonneg (by omega) hci
    · simp [hdi]
  have hSumB : sumInt (List.range (cert.n + 1)) (fun i => if cert.d ≤ i then (hCode.B i : Int) else 0) =
      (cert.refutedM : Int) * (cert.refutedM : Int) - (cert.refutedM : Int) := by
    have hs := hCode.hSum
    have hsplit := sumInt_B_zero_lt_d cert.n cert.d hCode.B (fun _ => 1) hd1 hCode.hMinDist
    simp only [Int.mul_one] at hsplit
    rw [hsplit, hCode.hB0] at hs
    omega
  have hIneqSum : sumInt cert.ineqs (fun iq =>
      sumInt (List.range (cert.n + 1)) (fun i => if cert.d ≤ i then (hCode.B i : Int) * ineqCoeffScaled cert.q cert.n D i iq else 0)) ≤
      (D : Int) * sumInt cert.ineqs (fun iq => ineqRHSScaled cert.q cert.n cert.refutedM iq) :=
    sum_ineqs_bound cert.q cert.n cert.d cert.refutedM hCode hd1 D rfl cert.ineqs
      (List.all_eq_true.mpr hIneqVals) hCaps
  have hDecomp : sumInt (List.range (cert.n + 1)) (fun i =>
      if cert.d ≤ i then (hCode.B i : Int) * certVarCoeff cert D i else 0) =
      (cert.uEqNum * (D : Int)) *
        sumInt (List.range (cert.n + 1)) (fun i => if cert.d ≤ i then (hCode.B i : Int) else 0) +
      (cert.uEqDen : Int) *
        sumInt cert.ineqs (fun iq =>
          sumInt (List.range (cert.n + 1)) (fun i => if cert.d ≤ i then (hCode.B i : Int) * ineqCoeffScaled cert.q cert.n D i iq else 0)) := by
    have hsplit : sumInt (List.range (cert.n + 1)) (fun i =>
        if cert.d ≤ i then (hCode.B i : Int) * certVarCoeff cert D i else 0) =
        sumInt (List.range (cert.n + 1)) (fun i =>
          (cert.uEqNum * (D : Int)) * (if cert.d ≤ i then (hCode.B i : Int) else 0) +
          (cert.uEqDen : Int) * sumInt cert.ineqs (fun iq =>
            if cert.d ≤ i then (hCode.B i : Int) * ineqCoeffScaled cert.q cert.n D i iq else 0)) := by
      apply sumInt_congr; intro i _
      by_cases hdi : cert.d ≤ i
      · simp only [hdi, ↓reduceIte, certVarCoeff]
        rw [Int.mul_add, Int.mul_comm (hCode.B i : Int) (cert.uEqNum * (D : Int))]
        have h2 : (hCode.B i : Int) * ((cert.uEqDen : Int) * sumInt cert.ineqs (fun iq => ineqCoeffScaled cert.q cert.n D i iq)) =
            (cert.uEqDen : Int) * sumInt cert.ineqs (fun iq => (hCode.B i : Int) * ineqCoeffScaled cert.q cert.n D i iq) := by
          rw [← Int.mul_assoc, Int.mul_comm (hCode.B i : Int) (cert.uEqDen : Int),
              Int.mul_assoc, ← sumInt_mul_left]
        rw [h2]
      · simp only [hdi, ↓reduceIte, Int.mul_zero]
        have hz : sumInt cert.ineqs (fun _ => (0 : Int)) = 0 := by rw [sumInt_const]; omega
        rw [hz]; omega
    rw [hsplit, sumInt_add, sumInt_mul_left, sumInt_mul_left, sumInt_swap]
  have hUpper : sumInt (List.range (cert.n + 1)) (fun i =>
      if cert.d ≤ i then (hCode.B i : Int) * certVarCoeff cert D i else 0) ≤
      (D : Int) * certRHS cert := by
    rw [hDecomp, hSumB]
    have hmulDen : (cert.uEqDen : Int) *
        sumInt cert.ineqs (fun iq =>
          sumInt (List.range (cert.n + 1)) (fun i => if cert.d ≤ i then (hCode.B i : Int) * ineqCoeffScaled cert.q cert.n D i iq else 0)) ≤
        (cert.uEqDen : Int) * ((D : Int) * sumInt cert.ineqs (fun iq => ineqRHSScaled cert.q cert.n cert.refutedM iq)) :=
      Int.mul_le_mul_of_nonneg_left hIneqSum (by omega)
    have hrhs_eq : (D : Int) * certRHS cert =
        (cert.uEqNum * (D : Int)) * ((cert.refutedM : Int) * (cert.refutedM : Int) - (cert.refutedM : Int)) +
        (cert.uEqDen : Int) * ((D : Int) * sumInt cert.ineqs (fun iq => ineqRHSScaled cert.q cert.n cert.refutedM iq)) := by
      simp only [certRHS, Int.mul_add]
      have a1 : (D : Int) * (cert.uEqNum * ((cert.refutedM : Int) * (cert.refutedM : Int) - (cert.refutedM : Int))) =
          (cert.uEqNum * (D : Int)) * ((cert.refutedM : Int) * (cert.refutedM : Int) - (cert.refutedM : Int)) := by
        rw [← Int.mul_assoc, Int.mul_comm (D : Int) cert.uEqNum]
      have a2 : (D : Int) * ((cert.uEqDen : Int) * sumInt cert.ineqs (fun iq => ineqRHSScaled cert.q cert.n cert.refutedM iq)) =
          (cert.uEqDen : Int) * ((D : Int) * sumInt cert.ineqs (fun iq => ineqRHSScaled cert.q cert.n cert.refutedM iq)) := by
        rw [← Int.mul_assoc, Int.mul_comm (D : Int) (cert.uEqDen : Int), Int.mul_assoc]
      rw [a1, a2]
    omega
  have hNeg : (D : Int) * certRHS cert < 0 := by
    have hpos : 0 < (D : Int) := by omega
    have hlt : 0 < (D : Int) * (-certRHS cert) := Int.mul_pos hpos (by omega)
    rw [Int.mul_neg] at hlt
    omega
  omega


/-! ## Section 10: All 35 Individual Machine-Checked Non-Binary Code Upper Bounds (q = 3, 4, 5) -/

def cert_a3_9_3 : FarkasCert := {
  q := 3, n := 9, d := 3, refutedM := 922,
  uEqNum := 4845734349, uEqDen := 128,
  ineqs := [
    .kraw 4 81153,
    .kraw 5 30385,
    .subspace [.coord 5] 416049480,
    .subspace [.rep 4, .rep 5] 219153635,
    .subspace [.rep 5, .mds 4 2] 246547840,
    .subspace [.parity 5] 92455440,
    .subspace [.mds 4 2] 25682067
  ]
}

/-- Exact kernel refutation of any (9, 922, 3)_3 code (hence A_3(9, 3) <= 921; zero external assumptions). -/
theorem refute_a3_9_3_M922 (hCode : QaryCodeDist 3 9 3 922) : False :=
  farkas_cert_sound cert_a3_9_3 (by decide) hCode trivial

def cert_a3_10_3 : FarkasCert := {
  q := 3, n := 10, d := 3, refutedM := 2756,
  uEqNum := 97868367088057, uEqDen := 1680,
  ineqs := [
    .kraw 9 4360059,
    .kraw 10 78022112,
    .subspace [.coord 6] 329000887846,
    .subspace [.rep 2, .mds 4 2, .mds 4 2] 37175241564,
    .subspace [.rep 3, .parity 3, .mds 4 2] 247834943763,
    .subspace [.rep 4] 63555894467,
    .subspace [.rep 4, .rep 5] 293436573416,
    .subspace [.mds 4 2] 28914076772
  ]
}

/-- Exact kernel refutation of any (10, 2756, 3)_3 code (hence A_3(10, 3) <= 2755; zero external assumptions). -/
theorem refute_a3_10_3_M2756 (hCode : QaryCodeDist 3 10 3 2756) : False :=
  farkas_cert_sound cert_a3_10_3 (by decide) hCode trivial

def cert_a3_10_4 : FarkasCert := {
  q := 3, n := 10, d := 4, refutedM := 888,
  uEqNum := 14248844, uEqDen := 5,
  ineqs := [
    .kraw 2 110902,
    .kraw 5 9644,
    .kraw 8 9644,
    .kraw 9 14465,
    .subspace [.coord 2] 111312021,
    .subspace [.coord 5] 885809345,
    .cap 3 33 2733979
  ]
}

/-- Exact kernel refutation of any (10, 888, 4)_3 code (hence A_3(10, 4) <= 887) under explicit shortened capacity A_3(7, 4) <= 33. -/
theorem refute_a3_10_4_M888 (hCode : QaryCodeDist 3 10 4 888)
    (hCap : CapHolds 10 888 hCode.B 3 33) : False :=
  farkas_cert_sound cert_a3_10_4 (by decide) hCode ⟨hCap, trivial⟩

def cert_a3_11_3 : FarkasCert := {
  q := 3, n := 11, d := 3, refutedM := 6991,
  uEqNum := 21028537184909, uEqDen := 220,
  ineqs := [
    .kraw 10 2122124,
    .kraw 11 30181326,
    .subspace [.coord 6] 141180698193,
    .subspace [.rep 3, .mds 4 2, .mds 4 2] 268915615606,
    .subspace [.rep 4] 169317239456,
    .subspace [.rep 5, .rep 5] 328674641296,
    .subspace [.parity 3, .mds 4 2] 67228903901,
    .subspace [.mds 4 2] 3361445195,
    .subspace [.mds 4 2, .mds 4 2] 21289152902
  ]
}

/-- Exact kernel refutation of any (11, 6991, 3)_3 code (hence A_3(11, 3) <= 6990; zero external assumptions). -/
theorem refute_a3_11_3_M6991 (hCode : QaryCodeDist 3 11 3 6991) : False :=
  farkas_cert_sound cert_a3_11_3 (by decide) hCode trivial

def cert_a3_12_5 : FarkasCert := {
  q := 3, n := 12, d := 5, refutedM := 1548,
  uEqNum := 12512719867, uEqDen := 512,
  ineqs := [
    .kraw 3 18825,
    .kraw 4 26619,
    .kraw 5 1552,
    .kraw 11 11133,
    .kraw 12 27137,
    .subspace [.coord 5] 350619452,
    .subspace [.rep 2, .mds 4 2] 331862033,
    .subspace [.rep 4, .rep 4, .rep 4] 317433249
  ]
}

/-- Exact kernel refutation of any (12, 1548, 5)_3 code (hence A_3(12, 5) <= 1547; zero external assumptions). -/
theorem refute_a3_12_5_M1548 (hCode : QaryCodeDist 3 12 5 1548) : False :=
  farkas_cert_sound cert_a3_12_5 (by decide) hCode trivial

def cert_a3_14_3 : FarkasCert := {
  q := 3, n := 14, d := 3, refutedM := 153431,
  uEqNum := 65204560721, uEqDen := 32,
  ineqs := [
    .kraw 4 10717491,
    .kraw 5 8080228,
    .kraw 6 4877804,
    .kraw 7 2879462,
    .kraw 8 924411,
    .kraw 11 721821,
    .kraw 12 3121387,
    .kraw 13 6242775,
    .kraw 14 10404624,
    .subspace [.coord 8] 430067864229,
    .subspace [.rep 5, .mds 4 2, .mds 4 2] 450951818130,
    .subspace [.parity 5, .mds 4 2] 118932347639
  ]
}

/-- Exact kernel refutation of any (14, 153431, 3)_3 code (hence A_3(14, 3) <= 153430; zero external assumptions). -/
theorem refute_a3_14_3_M153431 (hCode : QaryCodeDist 3 14 3 153431) : False :=
  farkas_cert_sound cert_a3_14_3 (by decide) hCode trivial

def cert_a3_14_8 : FarkasCert := {
  q := 3, n := 14, d := 8, refutedM := 235,
  uEqNum := 61052585, uEqDen := 728,
  ineqs := [
    .subspace [.coord 3] 315789,
    .subspace [.parity 3] 210526,
    .subspace [.mds 4 2] 473684
  ]
}

/-- Exact kernel refutation of any (14, 235, 8)_3 code (hence A_3(14, 8) <= 234; zero external assumptions). -/
theorem refute_a3_14_8_M235 (hCode : QaryCodeDist 3 14 8 235) : False :=
  farkas_cert_sound cert_a3_14_8 (by decide) hCode trivial

def cert_a3_15_3 : FarkasCert := {
  q := 3, n := 15, d := 3, refutedM := 434720,
  uEqNum := 52148324762, uEqDen := 1,
  ineqs := [
    .kraw 2 26819134942,
    .kraw 3 36904963468,
    .kraw 4 36704393014,
    .kraw 5 30906083536,
    .kraw 6 22792097003,
    .kraw 7 14550474727,
    .kraw 8 7548742527,
    .kraw 9 2568343731,
    .kraw 12 2607415897,
    .kraw 13 7822247691,
    .kraw 14 15644495383,
    .kraw 15 26074158972,
    .subspace [.coord 9] 3849132532785540
  ]
}

/-- Exact kernel refutation of any (15, 434720, 3)_3 code (hence A_3(15, 3) <= 434719; zero external assumptions). -/
theorem refute_a3_15_3_M434720 (hCode : QaryCodeDist 3 15 3 434720) : False :=
  farkas_cert_sound cert_a3_15_3 (by decide) hCode trivial

def cert_a3_15_9 : FarkasCert := {
  q := 3, n := 15, d := 9, refutedM := 165,
  uEqNum := 3332461, uEqDen := 42,
  ineqs := [
    .subspace [.coord 3] 354098,
    .subspace [.parity 3] 222951,
    .subspace [.mds 4 2] 422951
  ]
}

/-- Exact kernel refutation of any (15, 165, 9)_3 code (hence A_3(15, 9) <= 164; zero external assumptions). -/
theorem refute_a3_15_9_M165 (hCode : QaryCodeDist 3 15 9 165) : False :=
  farkas_cert_sound cert_a3_15_9 (by decide) hCode trivial

def cert_a3_16_5 : FarkasCert := {
  q := 3, n := 16, d := 5, refutedM := 77197,
  uEqNum := 101137140643589, uEqDen := 32032,
  ineqs := [
    .kraw 4 6323469,
    .kraw 5 3715469,
    .kraw 6 1169156,
    .kraw 7 318644,
    .kraw 10 34329,
    .kraw 11 78506,
    .kraw 14 392532,
    .kraw 15 1648636,
    .kraw 16 4396362,
    .subspace [.coord 7] 241744647391,
    .subspace [.rep 4, .mds 4 2, .mds 4 2] 687728420015,
    .subspace [.parity 3, .parity 4] 70508855489
  ]
}

/-- Exact kernel refutation of any (16, 77197, 5)_3 code (hence A_3(16, 5) <= 77196; zero external assumptions). -/
theorem refute_a3_16_5_M77197 (hCode : QaryCodeDist 3 16 5 77197) : False :=
  farkas_cert_sound cert_a3_16_5 (by decide) hCode trivial

def cert_a3_16_9 : FarkasCert := {
  q := 3, n := 16, d := 9, refutedM := 449,
  uEqNum := 7253893, uEqDen := 80,
  ineqs := [
    .subspace [.coord 3] 248705,
    .subspace [.parity 3] 145078,
    .subspace [.mds 4 2] 606218
  ]
}

/-- Exact kernel refutation of any (16, 449, 9)_3 code (hence A_3(16, 9) <= 448; zero external assumptions). -/
theorem refute_a3_16_9_M449 (hCode : QaryCodeDist 3 16 9 449) : False :=
  farkas_cert_sound cert_a3_16_9 (by decide) hCode trivial

def cert_a4_6_3 : FarkasCert := {
  q := 4, n := 6, d := 3, refutedM := 173,
  uEqNum := 1506023, uEqDen := 15,
  ineqs := [
    .subspace [.coord 3] 385542,
    .subspace [.rep 3, .rep 3] 216867,
    .subspace [.rep 6] 325301,
    .subspace [.parity 3] 72289
  ]
}

/-- Exact kernel refutation of any (6, 173, 3)_4 code (hence A_4(6, 3) <= 172; zero external assumptions). -/
theorem refute_a4_6_3_M173 (hCode : QaryCodeDist 4 6 3 173) : False :=
  farkas_cert_sound cert_a4_6_3 (by decide) hCode trivial

def cert_a4_7_3 : FarkasCert := {
  q := 4, n := 7, d := 3, refutedM := 586,
  uEqNum := 27950342671, uEqDen := 945,
  ineqs := [
    .kraw 7 5262,
    .subspace [.coord 4] 477324458,
    .subspace [.rep 3, .rep 4] 393792677,
    .subspace [.parity 4] 71598669,
    .subspace [.mds 5 2] 57278935
  ]
}

/-- Exact kernel refutation of any (7, 586, 3)_4 code (hence A_4(7, 3) <= 585; zero external assumptions). -/
theorem refute_a4_7_3_M586 (hCode : QaryCodeDist 4 7 3 586) : False :=
  farkas_cert_sound cert_a4_7_3 (by decide) hCode trivial

def cert_a4_8_3 : FarkasCert := {
  q := 4, n := 8, d := 3, refutedM := 2252,
  uEqNum := 220445452, uEqDen := 9,
  ineqs := [
    .kraw 5 8452,
    .subspace [.coord 5] 545256307,
    .subspace [.rep 3, .rep 5] 221510375,
    .subspace [.rep 4, .rep 4] 37273380,
    .subspace [.parity 5] 68157038,
    .subspace [.mds 5 2] 127794447
  ]
}

/-- Exact kernel refutation of any (8, 2252, 3)_4 code (hence A_4(8, 3) <= 2251; zero external assumptions). -/
theorem refute_a4_8_3_M2252 (hCode : QaryCodeDist 4 8 3 2252) : False :=
  farkas_cert_sound cert_a4_8_3 (by decide) hCode trivial

def cert_a4_8_4 : FarkasCert := {
  q := 4, n := 8, d := 4, refutedM := 585,
  uEqNum := 285963470, uEqDen := 27,
  ineqs := [
    .kraw 3 41304,
    .subspace [.coord 4] 511301013,
    .subspace [.rep 3, .mds 5 2] 354988989,
    .subspace [.parity 4] 76695152,
    .subspace [.mds 5 2] 56973541
  ]
}

/-- Exact kernel refutation of any (8, 585, 4)_4 code (hence A_4(8, 4) <= 584; zero external assumptions). -/
theorem refute_a4_8_4_M585 (hCode : QaryCodeDist 4 8 4 585) : False :=
  farkas_cert_sound cert_a4_8_4 (by decide) hCode trivial

def cert_a4_9_3 : FarkasCert := {
  q := 4, n := 9, d := 3, refutedM := 9015,
  uEqNum := 18114150463, uEqDen := 252,
  ineqs := [
    .subspace [.coord 6] 521827756,
    .subspace [.rep 3, .rep 3, .rep 3] 81535587,
    .subspace [.rep 4, .rep 5] 62680482,
    .subspace [.rep 5] 170078138,
    .subspace [.rep 6] 92491931,
    .subspace [.hex63] 71343639,
    .cap 1 2340 42466
  ]
}

/-- Exact kernel refutation of any (9, 9015, 3)_4 code (hence A_4(9, 3) <= 9014) under explicit shortened capacity A_4(8, 3) <= 2340. -/
theorem refute_a4_9_3_M9015 (hCode : QaryCodeDist 4 9 3 9015)
    (hCap : CapHolds 9 9015 hCode.B 1 2340) : False :=
  farkas_cert_sound cert_a4_9_3 (by decide) hCode ⟨hCap, trivial⟩

def cert_a4_9_4 : FarkasCert := {
  q := 4, n := 9, d := 4, refutedM := 2251,
  uEqNum := 5188359167, uEqDen := 81,
  ineqs := [
    .subspace [.coord 5] 467973092,
    .subspace [.rep 3] 47528517,
    .subspace [.rep 4, .mds 5 2] 177683533,
    .subspace [.rep 5] 179145949,
    .subspace [.parity 5] 58496636,
    .subspace [.mds 5 2] 69172273
  ]
}

/-- Exact kernel refutation of any (9, 2251, 4)_4 code (hence A_4(9, 4) <= 2250; zero external assumptions). -/
theorem refute_a4_9_4_M2251 (hCode : QaryCodeDist 4 9 4 2251) : False :=
  farkas_cert_sound cert_a4_9_4 (by decide) hCode trivial

def cert_a4_10_3 : FarkasCert := {
  q := 4, n := 10, d := 3, refutedM := 30258,
  uEqNum := 63671268504511, uEqDen := 1080,
  ineqs := [
    .kraw 10 116503,
    .subspace [.coord 6] 159506508100,
    .subspace [.rep 3, .rep 3, .rep 3] 99691567563,
    .subspace [.rep 5, .rep 5] 338168038825,
    .subspace [.rep 5, .mds 5 2] 251649999833,
    .subspace [.rep 6] 128909207788,
    .subspace [.parity 3, .parity 3] 21362478763,
    .subspace [.hex63] 712082625
  ]
}

/-- Exact kernel refutation of any (10, 30258, 3)_4 code (hence A_4(10, 3) <= 30257; zero external assumptions). -/
theorem refute_a4_10_3_M30258 (hCode : QaryCodeDist 4 10 3 30258) : False :=
  farkas_cert_sound cert_a4_10_3 (by decide) hCode trivial

def cert_a4_11_3 : FarkasCert := {
  q := 4, n := 11, d := 3, refutedM := 108517,
  uEqNum := 3618382961, uEqDen := 1,
  ineqs := [
    .kraw 2 1899650223,
    .kraw 3 2563020142,
    .kraw 4 2412254252,
    .kraw 5 1809190689,
    .kraw 6 1055361235,
    .kraw 7 391991316,
    .kraw 10 452297672,
    .kraw 11 1356893017,
    .subspace [.coord 7] 326059582680150
  ]
}

/-- Exact kernel refutation of any (11, 108517, 3)_4 code (hence A_4(11, 3) <= 108516; zero external assumptions). -/
theorem refute_a4_11_3_M108517 (hCode : QaryCodeDist 4 11 3 108517) : False :=
  farkas_cert_sound cert_a4_11_3 (by decide) hCode trivial

def cert_a4_11_4 : FarkasCert := {
  q := 4, n := 11, d := 4, refutedM := 30258,
  uEqNum := 3302808490092908, uEqDen := 56133,
  ineqs := [
    .kraw 9 4507,
    .subspace [.coord 6] 159189386764,
    .subspace [.rep 3, .rep 3, .rep 3] 99493366728,
    .subspace [.rep 5, .rep 5] 338363049933,
    .subspace [.rep 5, .mds 5 2] 244210991059,
    .subspace [.rep 6] 128352499899,
    .subspace [.rep 6, .mds 5 2] 9070693954,
    .subspace [.parity 3, .parity 3] 21320007156
  ]
}

/-- Exact kernel refutation of any (11, 30258, 4)_4 code (hence A_4(11, 4) <= 30257; zero external assumptions). -/
theorem refute_a4_11_4_M30258 (hCode : QaryCodeDist 4 11 4 30258) : False :=
  farkas_cert_sound cert_a4_11_4 (by decide) hCode trivial

def cert_a4_11_5 : FarkasCert := {
  q := 4, n := 11, d := 5, refutedM := 6215,
  uEqNum := 30924988478126, uEqDen := 2673,
  ineqs := [
    .kraw 3 12367903,
    .kraw 5 2134250,
    .kraw 11 3109249,
    .subspace [.coord 5] 378243929493,
    .subspace [.parity 5] 84054206554,
    .subspace [.mds 5 2] 154712273938,
    .subspace [.mds 5 2, .mds 5 2] 382971978612
  ]
}

/-- Exact kernel refutation of any (11, 6215, 5)_4 code (hence A_4(11, 5) <= 6214; zero external assumptions). -/
theorem refute_a4_11_5_M6215 (hCode : QaryCodeDist 4 11 5 6215) : False :=
  farkas_cert_sound cert_a4_11_5 (by decide) hCode trivial

def cert_a4_12_3 : FarkasCert := {
  q := 4, n := 12, d := 3, refutedM := 416592,
  uEqNum := 1252265568, uEqDen := 1,
  ineqs := [
    .kraw 2 708351464,
    .kraw 3 1009400836,
    .kraw 4 1024579796,
    .kraw 5 860141063,
    .kraw 6 607158398,
    .kraw 7 341526599,
    .kraw 8 123961506,
    .kraw 11 139140466,
    .kraw 12 417421398,
    .subspace [.coord 8] 492410317645125
  ]
}

/-- Exact kernel refutation of any (12, 416592, 3)_4 code (hence A_4(12, 3) <= 416591; zero external assumptions). -/
theorem refute_a4_12_3_M416592 (hCode : QaryCodeDist 4 12 3 416592) : False :=
  farkas_cert_sound cert_a4_12_3 (by decide) hCode trivial

def cert_a4_12_4 : FarkasCert := {
  q := 4, n := 12, d := 4, refutedM := 108517,
  uEqNum := 8641127217, uEqDen := 1,
  ineqs := [
    .kraw 2 3780491464,
    .kraw 3 4590596778,
    .kraw 4 3840499265,
    .kraw 5 2520327643,
    .kraw 6 1260163821,
    .kraw 7 390050707,
    .kraw 10 180023403,
    .kraw 11 270035105,
    .subspace [.coord 7] 778668906958272
  ]
}

/-- Exact kernel refutation of any (12, 108517, 4)_4 code (hence A_4(12, 4) <= 108516; zero external assumptions). -/
theorem refute_a4_12_4_M108517 (hCode : QaryCodeDist 4 12 4 108517) : False :=
  farkas_cert_sound cert_a4_12_4 (by decide) hCode trivial

def cert_a4_12_5 : FarkasCert := {
  q := 4, n := 12, d := 5, refutedM := 20774,
  uEqNum := 4323981064421, uEqDen := 59049,
  ineqs := [
    .subspace [.coord 6] 51067084,
    .subspace [.rep 3, .rep 3, .rep 6] 36239011,
    .subspace [.rep 5] 172584135,
    .subspace [.rep 5, .mds 5 2] 163241785,
    .subspace [.rep 6] 43786035,
    .subspace [.rep 6, .rep 6] 245486054,
    .subspace [.parity 5, .c1 1] 258527111,
    .subspace [.hex63] 29068785
  ]
}

/-- Exact kernel refutation of any (12, 20774, 5)_4 code (hence A_4(12, 5) <= 20773; zero external assumptions). -/
theorem refute_a4_12_5_M20774 (hCode : QaryCodeDist 4 12 5 20774) : False :=
  farkas_cert_sound cert_a4_12_5 (by decide) hCode trivial

def cert_a4_12_8 : FarkasCert := {
  q := 4, n := 12, d := 8, refutedM := 234,
  uEqNum := 94581, uEqDen := 1,
  ineqs := [
    .subspace [.coord 3] 606897,
    .subspace [.rep 3] 390148,
    .cap 1 60 2956
  ]
}

/-- Exact kernel refutation of any (12, 234, 8)_4 code (hence A_4(12, 8) <= 233) under explicit shortened capacity A_4(11, 8) <= 60. -/
theorem refute_a4_12_8_M234 (hCode : QaryCodeDist 4 12 8 234)
    (hCap : CapHolds 12 234 hCode.B 1 60) : False :=
  farkas_cert_sound cert_a4_12_8 (by decide) hCode ⟨hCap, trivial⟩

def cert_a5_7_3 : FarkasCert := {
  q := 5, n := 7, d := 3, refutedM := 2240,
  uEqNum := 2605190767, uEqDen := 224,
  ineqs := [
    .kraw 4 3367,
    .kraw 7 8718,
    .subspace [.coord 4] 210432624,
    .subspace [.rep 2, .rep 2] 20201532,
    .subspace [.rep 3, .rep 4] 269353759
  ]
}

/-- Exact kernel refutation of any (7, 2240, 3)_5 code (hence A_5(7, 3) <= 2239; zero external assumptions). -/
theorem refute_a5_7_3_M2240 (hCode : QaryCodeDist 5 7 3 2240) : False :=
  farkas_cert_sound cert_a5_7_3 (by decide) hCode trivial

def cert_a5_8_3 : FarkasCert := {
  q := 5, n := 8, d := 3, refutedM := 9589,
  uEqNum := 20441596202187, uEqDen := 896,
  ineqs := [
    .kraw 8 843860,
    .subspace [.coord 5] 381226381110,
    .subspace [.rep 3, .rep 5] 134191686151,
    .subspace [.rep 4, .rep 4] 299898086474,
    .subspace [.parity 5] 50830184148,
    .subspace [.mds 6 2] 133852818257
  ]
}

/-- Exact kernel refutation of any (8, 9589, 3)_5 code (hence A_5(8, 3) <= 9588; zero external assumptions). -/
theorem refute_a5_8_3_M9589 (hCode : QaryCodeDist 5 8 3 9589) : False :=
  farkas_cert_sound cert_a5_8_3 (by decide) hCode trivial

def cert_a5_8_4 : FarkasCert := {
  q := 5, n := 8, d := 4, refutedM := 2240,
  uEqNum := 26052380957147, uEqDen := 1120,
  ineqs := [
    .kraw 4 3366985,
    .kraw 7 2179521,
    .subspace [.coord 4] 420873086487,
    .subspace [.rep 2, .rep 2] 40403816303,
    .subspace [.rep 3, .rep 4] 538717550704
  ]
}

/-- Exact kernel refutation of any (8, 2240, 4)_5 code (hence A_5(8, 4) <= 2239; zero external assumptions). -/
theorem refute_a5_8_4_M2240 (hCode : QaryCodeDist 5 8 4 2240) : False :=
  farkas_cert_sound cert_a5_8_4 (by decide) hCode trivial

def cert_a5_9_3 : FarkasCert := {
  q := 5, n := 9, d := 3, refutedM := 43589,
  uEqNum := 64353426079, uEqDen := 1344,
  ineqs := [
    .subspace [.coord 6] 374896457,
    .subspace [.rep 3, .rep 3, .rep 3] 98068153,
    .subspace [.rep 4] 16224090,
    .subspace [.rep 4, .rep 5] 233535500,
    .subspace [.rep 6] 151501014,
    .subspace [.parity 3, .parity 3] 21422655,
    .subspace [.mds 6 2] 104352131
  ]
}

/-- Exact kernel refutation of any (9, 43589, 3)_5 code (hence A_5(9, 3) <= 43588; zero external assumptions). -/
theorem refute_a5_9_3_M43589 (hCode : QaryCodeDist 5 9 3 43589) : False :=
  farkas_cert_sound cert_a5_9_3 (by decide) hCode trivial

def cert_a5_9_4 : FarkasCert := {
  q := 5, n := 9, d := 4, refutedM := 9582,
  uEqNum := 81380231, uEqDen := 2688,
  ineqs := [
    .subspace [.coord 5] 358052,
    .subspace [.rep 3] 8912,
    .subspace [.rep 3, .mds 6 2] 407384,
    .subspace [.rep 4] 112667,
    .subspace [.parity 5] 47740,
    .subspace [.mds 6 2] 65245
  ]
}

/-- Exact kernel refutation of any (9, 9582, 4)_5 code (hence A_5(9, 4) <= 9581; zero external assumptions). -/
theorem refute_a5_9_4_M9582 (hCode : QaryCodeDist 5 9 4 9582) : False :=
  farkas_cert_sound cert_a5_9_4 (by decide) hCode trivial

def cert_a5_10_3 : FarkasCert := {
  q := 5, n := 10, d := 3, refutedM := 210111,
  uEqNum := 1982897005, uEqDen := 128,
  ineqs := [
    .kraw 3 907640,
    .kraw 4 928871,
    .kraw 5 767513,
    .kraw 6 489648,
    .kraw 7 199293,
    .kraw 10 305731,
    .subspace [.coord 7] 955410574494,
    .subspace [.parity 3, .parity 4] 44585826810
  ]
}

/-- Exact kernel refutation of any (10, 210111, 3)_5 code (hence A_5(10, 3) <= 210110; zero external assumptions). -/
theorem refute_a5_10_3_M210111 (hCode : QaryCodeDist 5 10 3 210111) : False :=
  farkas_cert_sound cert_a5_10_3 (by decide) hCode trivial

def cert_a5_10_4 : FarkasCert := {
  q := 5, n := 10, d := 4, refutedM := 43583,
  uEqNum := 321767131241, uEqDen := 6720,
  ineqs := [
    .subspace [.coord 6] 374896457,
    .subspace [.rep 3, .rep 3, .rep 3] 98068153,
    .subspace [.rep 4] 55146674,
    .subspace [.rep 4, .mds 6 2] 194612916,
    .subspace [.rep 6] 151501014,
    .subspace [.parity 3, .parity 3] 21422655,
    .subspace [.mds 6 2] 104352131
  ]
}

/-- Exact kernel refutation of any (10, 43583, 4)_5 code (hence A_5(10, 4) <= 43582; zero external assumptions). -/
theorem refute_a5_10_4_M43583 (hCode : QaryCodeDist 5 10 4 43583) : False :=
  farkas_cert_sound cert_a5_10_4 (by decide) hCode trivial

def cert_a5_11_3 : FarkasCert := {
  q := 5, n := 11, d := 3, refutedM := 1052869,
  uEqNum := 236199, uEqDen := 1,
  ineqs := [
    .kraw 2 144808,
    .kraw 3 217212,
    .kraw 4 232727,
    .kraw 5 206868,
    .kraw 6 155151,
    .kraw 7 93091,
    .kraw 8 36202,
    .kraw 11 51717,
    .subspace [.coord 8] 999998862224
  ]
}

/-- Exact kernel refutation of any (11, 1052869, 3)_5 code (hence A_5(11, 3) <= 1052868; zero external assumptions). -/
theorem refute_a5_11_3_M1052869 (hCode : QaryCodeDist 5 11 3 1052869) : False :=
  farkas_cert_sound cert_a5_11_3 (by decide) hCode trivial

def cert_a5_11_4 : FarkasCert := {
  q := 5, n := 11, d := 4, refutedM := 210131,
  uEqNum := 1022486633, uEqDen := 66,
  ineqs := [
    .kraw 3 660103,
    .kraw 4 591101,
    .kraw 5 418644,
    .kraw 6 222568,
    .kraw 7 72470,
    .kraw 10 27794,
    .subspace [.coord 7] 955412108905,
    .subspace [.parity 3, .parity 4] 44585898416
  ]
}

/-- Exact kernel refutation of any (11, 210131, 4)_5 code (hence A_5(11, 4) <= 210130; zero external assumptions). -/
theorem refute_a5_11_4_M210131 (hCode : QaryCodeDist 5 11 4 210131) : False :=
  farkas_cert_sound cert_a5_11_4 (by decide) hCode trivial

def cert_a5_11_5 : FarkasCert := {
  q := 5, n := 11, d := 5, refutedM := 43583,
  uEqNum := 2831550754685, uEqDen := 59136,
  ineqs := [
    .subspace [.coord 6] 374896457,
    .subspace [.rep 3, .rep 3, .rep 3] 98068153,
    .subspace [.rep 4] 55146674,
    .subspace [.rep 4, .mds 6 2] 194612916,
    .subspace [.rep 6] 151501014,
    .subspace [.parity 3, .parity 3] 21422655,
    .subspace [.mds 6 2] 104352131
  ]
}

/-- Exact kernel refutation of any (11, 43583, 5)_5 code (hence A_5(11, 5) <= 43582; zero external assumptions). -/
theorem refute_a5_11_5_M43583 (hCode : QaryCodeDist 5 11 5 43583) : False :=
  farkas_cert_sound cert_a5_11_5 (by decide) hCode trivial

end QarySubspaceBounds
