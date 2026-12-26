/-
  UniversalTorusCubing.lean
  Self-contained Init-only Lean 4.34.0 proof supporting PRF-008:
  Universal All-Prime-Powers Torus-Cubing Theorem (M(q+1, q-3) >= 2q^3 - 2q for all q >= 4),
  Sporadic GF(25) Order-3 Redei R_3 Cyclic Closure (M(26, 22) >= 46,800),
  and explicit GF(16)/GF(81) Frobenius counterexamples for full PGammaL(2, q).

  Zero Mathlib, zero sorry, zero admit, zero native_decide, zero custom axioms.

  Section Line Map:
    Section 1 (lines 24-158):   Abstract FieldData structure, Std AC instances, basic field lemmas
    Section 2 (lines 159-307):  Universal polynomial root-count bound via Horner factorization
    Section 3 (lines 308-572):  Projective line P1, Mobius maps, and <= 2 agreement bound
    Section 4 (lines 573-958):  Universal 4-branch coincidence bounds (x^3, x^2, Redei R_3),
                                Bezout identity, Sylvester resultant 64*a^3*Z^9, norm-1 torus cubing,
                                and automatic coset disjointness (|PGL(2,q) union g*PGL(2,q)| = 2|PGL(2,q)|)
    Section 5 (lines 959-1099): Hamming distance isometry & cyclic order-3 coset reduction
    Section 6 (lines 1100-1189): Concrete decide certificates (GF(25), GF(16), GF(81))
-/

namespace UniversalTorusCubing

-- ============================================================================
-- Section 1: Abstract FieldData structure & basic field lemmas
-- ============================================================================

structure FieldData (α : Type) where
  add : α → α → α
  mul : α → α → α
  neg : α → α
  inv : α → α
  zero : α
  one : α
  add_assoc : ∀ a b c, add (add a b) c = add a (add b c)
  add_comm : ∀ a b, add a b = add b a
  zero_add : ∀ a, add zero a = a
  add_neg : ∀ a, add a (neg a) = zero
  mul_assoc : ∀ a b c, mul (mul a b) c = mul a (mul b c)
  mul_comm : ∀ a b, mul a b = mul b a
  one_mul : ∀ a, mul one a = a
  mul_inv : ∀ a, a ≠ zero → mul a (inv a) = one
  left_distrib : ∀ a b c, mul a (add b c) = add (mul a b) (mul a c)
  zero_ne_one : zero ≠ one

namespace FieldData

variable {α : Type} (F : FieldData α)

def sub (a b : α) : α := F.add a (F.neg b)

theorem add_zero (a : α) : F.add a F.zero = a := by
  rw [F.add_comm]; exact F.zero_add a

theorem neg_add (a : α) : F.add (F.neg a) a = F.zero := by
  rw [F.add_comm]; exact F.add_neg a

theorem mul_one (a : α) : F.mul a F.one = a := by
  rw [F.mul_comm]; exact F.one_mul a

theorem inv_mul (a : α) (ha : a ≠ F.zero) : F.mul (F.inv a) a = F.one := by
  rw [F.mul_comm]; exact F.mul_inv a ha

theorem right_distrib (a b c : α) :
    F.mul (F.add a b) c = F.add (F.mul a c) (F.mul b c) := by
  rw [F.mul_comm, F.left_distrib, F.mul_comm c a, F.mul_comm c b]

theorem add_left_cancel {a b c : α} (h : F.add a b = F.add a c) : b = c := by
  have h1 := congrArg (F.add (F.neg a)) h
  rw [← F.add_assoc, ← F.add_assoc, F.neg_add, F.zero_add, F.zero_add] at h1
  exact h1

theorem add_left_comm (a b c : α) : F.add a (F.add b c) = F.add b (F.add a c) := by
  rw [← F.add_assoc, F.add_comm a b, F.add_assoc]

theorem mul_left_comm (a b c : α) : F.mul a (F.mul b c) = F.mul b (F.mul a c) := by
  rw [← F.mul_assoc, F.mul_comm a b, F.mul_assoc]

theorem add_swap_mid (a b c d : α) :
    F.add (F.add a b) (F.add c d) = F.add (F.add a c) (F.add b d) := by
  rw [F.add_assoc, F.add_left_comm b c d, ← F.add_assoc]

theorem mul_zero (a : α) : F.mul a F.zero = F.zero := by
  have h : F.add (F.mul a F.zero) (F.mul a F.zero) = F.add (F.mul a F.zero) F.zero := by
    rw [← F.left_distrib, F.zero_add, F.add_zero]
  exact F.add_left_cancel h

theorem zero_mul (a : α) : F.mul F.zero a = F.zero := by
  rw [F.mul_comm]; exact F.mul_zero a

theorem mul_neg (a b : α) : F.mul a (F.neg b) = F.neg (F.mul a b) := by
  have h : F.add (F.mul a b) (F.mul a (F.neg b)) = F.add (F.mul a b) (F.neg (F.mul a b)) := by
    rw [← F.left_distrib, F.add_neg, F.mul_zero, F.add_neg]
  exact F.add_left_cancel h

theorem neg_mul (a b : α) : F.mul (F.neg a) b = F.neg (F.mul a b) := by
  rw [F.mul_comm, F.mul_neg, F.mul_comm]

theorem neg_add_distrib (a b : α) : F.neg (F.add a b) = F.add (F.neg a) (F.neg b) := by
  have h : F.add (F.add a b) (F.neg (F.add a b)) =
           F.add (F.add a b) (F.add (F.neg a) (F.neg b)) := by
    rw [F.add_neg, F.add_swap_mid a b (F.neg a) (F.neg b), F.add_neg, F.add_neg, F.zero_add]
  exact F.add_left_cancel h

theorem sub_self (a : α) : F.sub a a = F.zero := F.add_neg a

theorem sub_eq_zero_iff (a b : α) : F.sub a b = F.zero ↔ a = b := by
  constructor
  · intro h
    have h1 : F.add (F.neg b) a = F.add (F.neg b) b := by
      rw [F.add_comm (F.neg b) a]; unfold sub at h; rw [h, F.neg_add]
    exact F.add_left_cancel h1
  · intro h; subst h; exact F.sub_self a

theorem add_eq_zero_iff (a b : α) : F.add a b = F.zero ↔ a = F.neg b := by
  constructor
  · intro h
    have h1 : F.add b a = F.add b (F.neg b) := by rw [F.add_comm, h, F.add_neg]
    exact F.add_left_cancel h1
  · intro h; subst h; exact F.neg_add b

theorem mul_eq_zero_of_ne_left {a b : α} (ha : a ≠ F.zero) (h : F.mul a b = F.zero) :
    b = F.zero := by
  have h1 := congrArg (F.mul (F.inv a)) h
  rw [← F.mul_assoc, F.inv_mul a ha, F.one_mul, F.mul_zero] at h1
  exact h1

theorem mul_eq_zero {a b : α} (h : F.mul a b = F.zero) : a = F.zero ∨ b = F.zero := by
  by_cases ha : a = F.zero
  · exact Or.inl ha
  · exact Or.inr (F.mul_eq_zero_of_ne_left ha h)

theorem mul_ne_zero {a b : α} (ha : a ≠ F.zero) (hb : b ≠ F.zero) :
    F.mul a b ≠ F.zero := fun h => by
  cases F.mul_eq_zero h with
  | inl h1 => exact ha h1
  | inr h2 => exact hb h2

theorem sub_mul (a b c : α) : F.mul (F.sub a b) c = F.sub (F.mul a c) (F.mul b c) := by
  unfold sub; rw [F.right_distrib, F.neg_mul]

theorem mul_sub (a b c : α) : F.mul a (F.sub b c) = F.sub (F.mul a b) (F.mul a c) := by
  unfold sub; rw [F.left_distrib, F.mul_neg]

-- Register associative/commutative instances locally for clean ac_rfl proofs
local instance : Std.Associative F.add := ⟨F.add_assoc⟩
local instance : Std.Commutative F.add := ⟨F.add_comm⟩
local instance : Std.Associative F.mul := ⟨F.mul_assoc⟩
local instance : Std.Commutative F.mul := ⟨F.mul_comm⟩

def sq (x : α) : α := F.mul x x
def cb (x : α) : α := F.mul x (F.mul x x)

def ofNat : Nat → α
  | 0 => F.zero
  | 1 => F.one
  | n + 2 => F.add (ofNat (n + 1)) F.one

-- ============================================================================
-- Section 2: Universal polynomial root-count bound via Horner factorization
-- ============================================================================

/-- Evaluate polynomial given lowest-degree coefficient first:
    polyEval [a0, a1, ..., ad] x = a0 + x*(a1 + x*(... + x*ad)). -/
def polyEval : List α → α → α
  | [], _ => F.zero
  | c :: cs, x => F.add c (F.mul x (polyEval cs x))

/-- Exact Horner synthetic division: returns (q, rem) such that P(x) = (x - r)*Q(x) + rem. -/
def hornerDiv : List α → α → List α × α
  | [], _ => ([], F.zero)
  | [c0], _ => ([], c0)
  | c :: rest, r =>
    let (qt, rem) := hornerDiv rest r
    (rem :: qt, F.add c (F.mul r rem))

theorem hornerDiv_spec (p : List α) (r x : α) :
    F.polyEval p x = F.add (F.mul (F.sub x r) (F.polyEval (F.hornerDiv p r).1 x)) (F.hornerDiv p r).2 := by
  induction p with
  | nil => simp [polyEval, hornerDiv, F.mul_zero, F.zero_add]
  | cons c rest ih =>
    cases rest with
    | nil => simp [polyEval, hornerDiv, F.mul_zero, F.zero_add, F.add_zero]
    | cons c1 cs =>
      simp only [polyEval, hornerDiv]
      have hih : F.polyEval (c1 :: cs) x =
          F.add (F.mul (F.sub x r) (F.polyEval (F.hornerDiv (c1 :: cs) r).1 x))
                (F.hornerDiv (c1 :: cs) r).2 := ih
      simp only [polyEval] at hih
      rw [hih]
      generalize F.polyEval (F.hornerDiv (c1 :: cs) r).1 x = q1
      generalize (F.hornerDiv (c1 :: cs) r).2 = rem1
      unfold sub
      simp only [F.left_distrib, F.right_distrib, F.neg_mul, F.mul_neg]
      have hcancel : F.add (F.neg (F.mul r rem1)) (F.mul r rem1) = F.zero := F.neg_add _
      calc F.add c (F.add (F.add (F.mul x (F.mul x q1)) (F.neg (F.mul x (F.mul r q1)))) (F.mul x rem1))
          = F.add (F.add (F.neg (F.mul r rem1)) (F.mul r rem1))
                  (F.add c (F.add (F.add (F.mul x (F.mul x q1)) (F.neg (F.mul x (F.mul r q1)))) (F.mul x rem1))) := by
              rw [hcancel, F.zero_add]
        _ = F.add (F.add (F.add (F.mul x rem1) (F.neg (F.mul r rem1)))
                         (F.add (F.mul x (F.mul x q1)) (F.neg (F.mul r (F.mul x q1)))))
                  (F.add c (F.mul r rem1)) := by
              have hc : F.mul x (F.mul r q1) = F.mul r (F.mul x q1) := by ac_rfl
              rw [hc]; ac_rfl

theorem hornerDiv_rem_eq_eval (p : List α) (r : α) :
    (F.hornerDiv p r).2 = F.polyEval p r := by
  have h := F.hornerDiv_spec p r r
  rw [F.sub_self, F.zero_mul, F.zero_add] at h
  exact h.symm

theorem hornerDiv_length (p : List α) (r : α) :
    (F.hornerDiv p r).1.length = p.length - 1 := by
  induction p with
  | nil => simp [hornerDiv]
  | cons _ rest ih =>
    cases rest with
    | nil => simp [hornerDiv]
    | cons _ _ => simp [hornerDiv, ih]

theorem hornerDiv_getLast (p : List α) (r : α) (hl : 2 ≤ p.length) :
    (F.hornerDiv p r).1.getLast? = p.getLast? := by
  induction p with
  | nil => simp at hl
  | cons c rest ih =>
    cases rest with
    | nil => simp at hl
    | cons c1 cs =>
      cases cs with
      | nil => simp [hornerDiv]
      | cons c2 cs2 =>
        have hlen2 : 2 ≤ (c1 :: c2 :: cs2).length := by simp
        have hih := ih hlen2
        have hne : (F.hornerDiv (c1 :: c2 :: cs2) r).1 ≠ [] := by
          intro he
          have hlen := F.hornerDiv_length (c1 :: c2 :: cs2) r
          rw [he] at hlen; simp at hlen
        have hstep : (F.hornerDiv (c :: c1 :: c2 :: cs2) r).1 =
            (F.hornerDiv (c1 :: c2 :: cs2) r).2 :: (F.hornerDiv (c1 :: c2 :: cs2) r).1 := rfl
        rw [hstep, List.getLast?_cons_of_ne_nil hne, hih]
        rfl

/-- Universal root bound over ANY field: a polynomial with nonzero leading coefficient
    (last element of coefficient list, degree d = p.length - 1) has at most d distinct roots. -/
theorem poly_roots_le_deg (d : Nat) :
    ∀ (p : List α) (lead : α),
      p.length = d + 1 → p.getLast? = some lead → lead ≠ F.zero →
      ∀ (L : List α), L.Nodup → (∀ x ∈ L, F.polyEval p x = F.zero) → L.length ≤ d := by
  induction d with
  | zero =>
    intro p lead hlen hlast hlead L _ hroots
    cases p with
    | nil => simp at hlen
    | cons c rest =>
      cases rest with
      | cons _ _ => simp at hlen
      | nil =>
        simp at hlast; subst hlast
        cases L with
        | nil => simp
        | cons x _ =>
          have hx := hroots x (List.Mem.head _)
          simp [polyEval, F.mul_zero, F.add_zero] at hx
          exact absurd hx hlead
  | succ k ih =>
    intro p lead hlen hlast hlead L hnd hroots
    cases L with
    | nil => simp
    | cons r rest =>
      have hr : F.polyEval p r = F.zero := hroots r (List.Mem.head _)
      have hrem : (F.hornerDiv p r).2 = F.zero := by rw [F.hornerDiv_rem_eq_eval, hr]
      have hq_len : (F.hornerDiv p r).1.length = k + 1 := by
        rw [F.hornerDiv_length, hlen]; omega
      have hq_last : (F.hornerDiv p r).1.getLast? = some lead := by
        rw [F.hornerDiv_getLast p r (by omega), hlast]
      have hrest_nd := (List.nodup_cons.mp hnd).2
      have hrest_r : ∀ x ∈ rest, F.polyEval (F.hornerDiv p r).1 x = F.zero := by
        intro x hx
        have hx0 := hroots x (List.Mem.tail r hx)
        have hxr : x ≠ r := fun heq => (List.nodup_cons.mp hnd).1 (heq ▸ hx)
        have hsub_ne : F.sub x r ≠ F.zero := fun h => hxr ((F.sub_eq_zero_iff x r).mp h)
        have hspec := F.hornerDiv_spec p r x
        rw [hx0, hrem, F.add_zero] at hspec
        exact F.mul_eq_zero_of_ne_left hsub_ne hspec.symm
      have hle := ih (F.hornerDiv p r).1 lead hq_len hq_last hlead rest hrest_nd hrest_r
      simp; omega

theorem eval4_roots_le_4 (c0 c1 c2 c3 c4 : α) (hc4 : c4 ≠ F.zero)
    (L : List α) (hnd : L.Nodup)
    (hroots : ∀ x ∈ L, F.polyEval [c0, c1, c2, c3, c4] x = F.zero) : L.length ≤ 4 :=
  F.poly_roots_le_deg 4 [c0, c1, c2, c3, c4] c4 rfl rfl hc4 L hnd hroots

theorem eval3_roots_le_3 (c0 c1 c2 c3 : α) (hc3 : c3 ≠ F.zero)
    (L : List α) (hnd : L.Nodup)
    (hroots : ∀ x ∈ L, F.polyEval [c0, c1, c2, c3] x = F.zero) : L.length ≤ 3 :=
  F.poly_roots_le_deg 3 [c0, c1, c2, c3] c3 rfl rfl hc3 L hnd hroots

theorem eval2_roots_le_2 (c0 c1 c2 : α) (hc2 : c2 ≠ F.zero)
    (L : List α) (hnd : L.Nodup)
    (hroots : ∀ x ∈ L, F.polyEval [c0, c1, c2] x = F.zero) : L.length ≤ 2 :=
  F.poly_roots_le_deg 2 [c0, c1, c2] c2 rfl rfl hc2 L hnd hroots

theorem eval1_roots_le_1 (c0 c1 : α) (hc1 : c1 ≠ F.zero)
    (L : List α) (hnd : L.Nodup)
    (hroots : ∀ x ∈ L, F.polyEval [c0, c1] x = F.zero) : L.length ≤ 1 :=
  F.poly_roots_le_deg 1 [c0, c1] c1 rfl rfl hc1 L hnd hroots

-- ============================================================================
-- Section 3: Projective line P1, Mobius maps, and <= 2 agreement bound
-- ============================================================================

abbrev P1 (α : Type) := Option α  -- none = infinity, some x = [x : 1]

structure Mobius (α : Type) (F : FieldData α) where
  a : α
  b : α
  c : α
  d : α
  det_ne_zero : F.sub (F.mul a d) (F.mul b c) ≠ F.zero

def mobiusEval [DecidableEq α] (h : Mobius α F) (p : P1 α) : P1 α :=
  match p with
  | none =>
    if h.c = F.zero then none else some (F.mul h.a (F.inv h.c))
  | some x =>
    let den := F.add (F.mul h.c x) h.d
    if den = F.zero then none else some (F.mul (F.add (F.mul h.a x) h.b) (F.inv den))

private def finiteOfP1 (L : List (P1 α)) : List α :=
  L.filterMap id

private theorem finiteOfP1_nodup {L : List (P1 α)} (hnd : L.Nodup) :
    (finiteOfP1 L).Nodup := by
  induction L with
  | nil => simp [finiteOfP1]
  | cons p rest ih =>
    have hp := (List.nodup_cons.mp hnd).1
    have hr := (List.nodup_cons.mp hnd).2
    cases p with
    | none => simpa [finiteOfP1] using ih hr
    | some x =>
      simp only [finiteOfP1, List.filterMap_cons, id_eq]
      apply List.nodup_cons.mpr
      refine ⟨?_, ih hr⟩
      intro hx
      obtain ⟨y, hy, hyx⟩ := List.mem_filterMap.mp hx
      cases y with
      | none => simp at hyx
      | some z => simp at hyx; subst hyx; exact hp hy

private theorem length_le_finite_plus_one [DecidableEq α] {L : List (P1 α)} (hnd : L.Nodup) :
    L.length ≤ (finiteOfP1 L).length + 1 := by
  have aux : ∀ (M : List (P1 α)), M.Nodup →
      M.length ≤ (finiteOfP1 M).length + (if none ∈ M then 1 else 0) := by
    intro M
    induction M with
    | nil => simp [finiteOfP1]
    | cons p rest ih =>
      intro hndM
      have hp := (List.nodup_cons.mp hndM).1
      have hr := ih (List.nodup_cons.mp hndM).2
      cases p with
      | none => simp only [finiteOfP1, List.filterMap_cons, id_eq, List.mem_cons, true_or,
                           ↓reduceIte, List.length_cons] at hr ⊢
                simp [hp] at hr; omega
      | some _ =>
        by_cases hn : none ∈ rest
        · simp [finiteOfP1, hn] at hr ⊢; omega
        · simp [finiteOfP1, hn] at hr ⊢; omega
  have h := aux L hnd
  by_cases hn : none ∈ L <;> simp [hn] at h <;> omega

private theorem length_eq_finite_of_none_not_mem {L : List (P1 α)} (hnone : none ∉ L) :
    L.length = (finiteOfP1 L).length := by
  induction L with
  | nil => simp [finiteOfP1]
  | cons p rest ih =>
    cases p with
    | none => exact absurd (List.Mem.head _) hnone
    | some _ =>
      have hr : none ∉ rest := fun h => hnone (List.Mem.tail _ h)
      simp [finiteOfP1, ih hr]

private theorem mobius_c_zero_d_ne_zero (h : Mobius α F) (hc : h.c = F.zero) :
    h.d ≠ F.zero := by
  intro hd; apply h.det_ne_zero
  rw [hc, hd, F.mul_zero, F.mul_zero, F.sub_self]

private theorem mobius_num_ne_of_den_zero (h : Mobius α F) (x : α)
    (hd0 : F.add (F.mul h.c x) h.d = F.zero) :
    F.add (F.mul h.a x) h.b ≠ F.zero := by
  intro hna0; apply h.det_ne_zero
  have hb : h.b = F.neg (F.mul h.a x) := by
    rw [F.add_comm] at hna0; exact (F.add_eq_zero_iff _ _).mp hna0
  have hd : h.d = F.neg (F.mul h.c x) := by
    rw [F.add_comm] at hd0; exact (F.add_eq_zero_iff _ _).mp hd0
  rw [hb, hd, F.mul_neg, F.neg_mul]
  have heq : F.mul h.a (F.mul h.c x) = F.mul (F.mul h.a x) h.c := by ac_rfl
  rw [heq]; exact F.sub_self _

private theorem cross_linear_eq (a1 b1 c1 d1 a2 b2 c2 d2 x : α) :
    F.sub (F.mul (F.add (F.mul a1 x) b1) (F.add (F.mul c2 x) d2))
          (F.mul (F.add (F.mul a2 x) b2) (F.add (F.mul c1 x) d1)) =
    F.polyEval [F.sub (F.mul b1 d2) (F.mul b2 d1),
                F.sub (F.add (F.mul a1 d2) (F.mul b1 c2)) (F.add (F.mul a2 d1) (F.mul b2 c1)),
                F.sub (F.mul a1 c2) (F.mul a2 c1)] x := by
  simp only [polyEval, sub, F.left_distrib, F.right_distrib, F.neg_add_distrib,
             F.mul_neg, F.mul_zero, F.add_zero]
  ac_rfl

/-- Distinct Mobius maps in PGL(2, F) agree on at most 2 points of P^1(F)
    (internal minimum Hamming distance >= q - 1). -/
theorem mobius_distinct_agree_le_2 [DecidableEq α] (h1 h2 : Mobius α F)
    (hne : ∃ p : P1 α, F.mobiusEval h1 p ≠ F.mobiusEval h2 p)
    (L : List (P1 α)) (hnd : L.Nodup)
    (hagree : ∀ p ∈ L, F.mobiusEval h1 p = F.mobiusEval h2 p) :
    L.length ≤ 2 := by
  let k2 := F.sub (F.mul h1.a h2.c) (F.mul h2.a h1.c)
  let k1 := F.sub (F.add (F.mul h1.a h2.d) (F.mul h1.b h2.c))
                  (F.add (F.mul h2.a h1.d) (F.mul h2.b h1.c))
  let k0 := F.sub (F.mul h1.b h2.d) (F.mul h2.b h1.d)
  have hfin_nd := finiteOfP1_nodup hnd
  have hfin_r : ∀ x ∈ finiteOfP1 L, F.polyEval [k0, k1, k2] x = F.zero := by
    intro x hx
    obtain ⟨p, hp, hpx⟩ := List.mem_filterMap.mp hx
    cases p with
    | none => simp at hpx
    | some z =>
      have hzx : z = x := by simpa using hpx
      subst hzx
      have hag := hagree (some z) hp
      unfold mobiusEval at hag
      rw [← F.cross_linear_eq h1.a h1.b h1.c h1.d h2.a h2.b h2.c h2.d z]
      by_cases hd1 : F.add (F.mul h1.c z) h1.d = F.zero
      · by_cases hd2 : F.add (F.mul h2.c z) h2.d = F.zero
        · rw [hd1, hd2, F.mul_zero, F.mul_zero, F.sub_self]
        · simp [hd1, hd2] at hag
      · by_cases hd2 : F.add (F.mul h2.c z) h2.d = F.zero
        · simp [hd1, hd2] at hag
        · simp [hd1, hd2] at hag
          apply (F.sub_eq_zero_iff _ _).mpr
          have t := congrArg (fun u => F.mul (F.mul u (F.add (F.mul h1.c z) h1.d))
                                           (F.add (F.mul h2.c z) h2.d)) hag
          simp only [F.mul_assoc, F.inv_mul _ hd1, F.mul_one] at t
          rw [F.mul_comm (F.add (F.mul h1.c z) h1.d) (F.add (F.mul h2.c z) h2.d),
              ← F.mul_assoc (F.inv _) (F.add (F.mul h2.c z) h2.d),
              F.inv_mul _ hd2, F.one_mul] at t
          exact t
  by_cases hk2 : k2 ≠ F.zero
  · have hnone : none ∉ L := by
      intro hn
      have hag := hagree none hn
      unfold mobiusEval at hag
      by_cases h1c : h1.c = F.zero
      · by_cases h2c : h2.c = F.zero
        · exact hk2 (by show F.sub _ _ = F.zero; rw [h1c, h2c, F.mul_zero, F.mul_zero, F.sub_self])
        · simp [h1c, h2c] at hag
      · by_cases h2c : h2.c = F.zero
        · simp [h1c, h2c] at hag
        · simp [h1c, h2c] at hag
          have heq : F.mul h1.a h2.c = F.mul h2.a h1.c := by
            have t := congrArg (fun u => F.mul (F.mul u h1.c) h2.c) hag
            simp only [F.mul_assoc, F.inv_mul _ h1c, F.mul_one] at t
            rw [F.mul_comm h1.c h2.c, ← F.mul_assoc (F.inv h2.c) h2.c,
                F.inv_mul _ h2c, F.one_mul] at t
            exact t
          exact hk2 ((F.sub_eq_zero_iff _ _).mpr heq)
    rw [length_eq_finite_of_none_not_mem hnone]
    exact F.eval2_roots_le_2 k0 k1 k2 hk2 (finiteOfP1 L) hfin_nd hfin_r
  · have hk2z : k2 = F.zero := Classical.not_not.mp hk2
    have hlen := length_le_finite_plus_one hnd
    by_cases hk1 : k1 ≠ F.zero
    · have hr1 : ∀ x ∈ finiteOfP1 L, F.polyEval [k0, k1] x = F.zero := by
        intro x hx; have h := hfin_r x hx
        simp only [polyEval] at h ⊢
        rw [hk2z, F.mul_zero, F.add_zero] at h; exact h
      have := F.eval1_roots_le_1 k0 k1 hk1 (finiteOfP1 L) hfin_nd hr1; omega
    · have hk1z : k1 = F.zero := Classical.not_not.mp hk1
      have hk0 : k0 ≠ F.zero := by
        intro hk0z
        obtain ⟨p, hp⟩ := hne; apply hp; unfold mobiusEval
        have h12 : F.mul h1.a h2.c = F.mul h2.a h1.c := (F.sub_eq_zero_iff _ _).mp hk2z
        have h13 : F.add (F.mul h1.a h2.d) (F.mul h1.b h2.c) =
                   F.add (F.mul h2.a h1.d) (F.mul h2.b h1.c) := (F.sub_eq_zero_iff _ _).mp hk1z
        have h14 : F.mul h1.b h2.d = F.mul h2.b h1.d := (F.sub_eq_zero_iff _ _).mp hk0z
        cases p with
        | none =>
          by_cases h1c : h1.c = F.zero
          · by_cases h2c : h2.c = F.zero
            · simp [h1c, h2c]
            · rw [h1c, F.mul_zero] at h12
              have ha1z := F.mul_eq_zero_of_ne_left h2c (by rw [F.mul_comm]; exact h12)
              have h1d_ne := F.mobius_c_zero_d_ne_zero h1 h1c
              rw [h1c, F.mul_zero, F.add_zero, ha1z, F.zero_mul, F.zero_add] at h13
              -- Multiply h14 by h2.c and substitute h13 (h1.b*h2.c = h2.a*h1.d)
              have hdet2 : F.mul h1.d (F.sub (F.mul h2.a h2.d) (F.mul h2.b h2.c)) = F.zero := by
                rw [F.mul_sub]
                have e1 : F.mul h1.d (F.mul h2.a h2.d) = F.mul h2.d (F.mul h1.b h2.c) := by
                  calc F.mul h1.d (F.mul h2.a h2.d)
                      = F.mul h2.d (F.mul h2.a h1.d) := by ac_rfl
                    _ = F.mul h2.d (F.mul h1.b h2.c) := by rw [← h13]
                have e2 : F.mul h1.d (F.mul h2.b h2.c) = F.mul h2.d (F.mul h1.b h2.c) := by
                  calc F.mul h1.d (F.mul h2.b h2.c)
                      = F.mul h2.c (F.mul h2.b h1.d) := by ac_rfl
                    _ = F.mul h2.c (F.mul h1.b h2.d) := by rw [← h14]
                    _ = F.mul h2.d (F.mul h1.b h2.c) := by ac_rfl
                rw [e1, e2, F.sub_self]
              exact absurd (F.mul_eq_zero_of_ne_left h1d_ne hdet2) h2.det_ne_zero
          · by_cases h2c : h2.c = F.zero
            · rw [h2c, F.mul_zero] at h12
              have ha2z := F.mul_eq_zero_of_ne_left h1c (by rw [F.mul_comm]; exact h12.symm)
              have h2d_ne := F.mobius_c_zero_d_ne_zero h2 h2c
              rw [h2c, F.mul_zero, F.add_zero, ha2z, F.zero_mul, F.zero_add] at h13
              have hdet1 : F.mul h2.d (F.sub (F.mul h1.a h1.d) (F.mul h1.b h1.c)) = F.zero := by
                rw [F.mul_sub]
                have e1 : F.mul h2.d (F.mul h1.a h1.d) = F.mul h1.d (F.mul h2.b h1.c) := by
                  calc F.mul h2.d (F.mul h1.a h1.d)
                      = F.mul h1.d (F.mul h1.a h2.d) := by ac_rfl
                    _ = F.mul h1.d (F.mul h2.b h1.c) := by rw [h13]
                have e2 : F.mul h2.d (F.mul h1.b h1.c) = F.mul h1.d (F.mul h2.b h1.c) := by
                  calc F.mul h2.d (F.mul h1.b h1.c)
                      = F.mul h1.c (F.mul h1.b h2.d) := by ac_rfl
                    _ = F.mul h1.c (F.mul h2.b h1.d) := by rw [h14]
                    _ = F.mul h1.d (F.mul h2.b h1.c) := by ac_rfl
                rw [e1, e2, F.sub_self]
              exact absurd (F.mul_eq_zero_of_ne_left h2d_ne hdet1) h1.det_ne_zero
            · simp only [h1c, h2c, ↓reduceIte, Option.some.injEq]
              calc F.mul h1.a (F.inv h1.c)
                  = F.mul h1.a (F.mul (F.inv h1.c) (F.mul h2.c (F.inv h2.c))) := by
                      rw [F.mul_inv _ h2c, F.mul_one]
                _ = F.mul (F.mul (F.mul h1.a h2.c) (F.inv h1.c)) (F.inv h2.c) := by ac_rfl
                _ = F.mul (F.mul (F.mul h2.a h1.c) (F.inv h1.c)) (F.inv h2.c) := by rw [h12]
                _ = F.mul h2.a (F.inv h2.c) := by
                      rw [F.mul_assoc h2.a h1.c (F.inv h1.c), F.mul_inv _ h1c, F.mul_one]
        | some z =>
          have hcross0 : F.mul (F.add (F.mul h1.a z) h1.b) (F.add (F.mul h2.c z) h2.d) =
                         F.mul (F.add (F.mul h2.a z) h2.b) (F.add (F.mul h1.c z) h1.d) := by
            apply (F.sub_eq_zero_iff _ _).mp
            rw [F.cross_linear_eq]
            change F.polyEval [k0, k1, k2] z = F.zero
            rw [hk0z, hk1z, hk2z]
            simp only [polyEval, F.mul_zero, F.add_zero]
          by_cases hd1 : F.add (F.mul h1.c z) h1.d = F.zero
          · by_cases hd2 : F.add (F.mul h2.c z) h2.d = F.zero
            · simp [hd1, hd2]
            · rw [hd1, F.mul_zero] at hcross0
              cases F.mul_eq_zero hcross0 with
              | inl hna => exact absurd hna (F.mobius_num_ne_of_den_zero h1 z hd1)
              | inr hdz => exact absurd hdz hd2
          · by_cases hd2 : F.add (F.mul h2.c z) h2.d = F.zero
            · rw [hd2, F.mul_zero] at hcross0
              cases F.mul_eq_zero hcross0.symm with
              | inl hna => exact absurd hna (F.mobius_num_ne_of_den_zero h2 z hd2)
              | inr hdz => exact absurd hdz hd1
            · simp only [hd1, hd2, ↓reduceIte, Option.some.injEq]
              calc F.mul (F.add (F.mul h1.a z) h1.b) (F.inv (F.add (F.mul h1.c z) h1.d))
                  = F.mul (F.mul (F.add (F.mul h1.a z) h1.b) (F.add (F.mul h2.c z) h2.d))
                          (F.mul (F.inv (F.add (F.mul h1.c z) h1.d)) (F.inv (F.add (F.mul h2.c z) h2.d))) := by
                      rw [F.mul_assoc, F.mul_left_comm (F.add (F.mul h2.c z) h2.d),
                          F.mul_inv _ hd2, F.mul_one]
                _ = F.mul (F.mul (F.add (F.mul h2.a z) h2.b) (F.add (F.mul h1.c z) h1.d))
                          (F.mul (F.inv (F.add (F.mul h1.c z) h1.d)) (F.inv (F.add (F.mul h2.c z) h2.d))) := by
                      rw [hcross0]
                _ = F.mul (F.add (F.mul h2.a z) h2.b) (F.inv (F.add (F.mul h2.c z) h2.d)) := by
                      rw [F.mul_assoc, ← F.mul_assoc (F.add (F.mul h1.c z) h1.d),
                          F.mul_inv _ hd1, F.one_mul]
      have hr0 : ∀ x ∈ finiteOfP1 L, F.polyEval [k0] x = F.zero := by
        intro x hx; have h := hfin_r x hx
        simp only [polyEval] at h ⊢
        rw [hk2z, hk1z, F.mul_zero, F.add_zero, F.mul_zero, F.add_zero] at h; exact h
      have := F.poly_roots_le_deg 0 [k0] k0 rfl rfl hk0 (finiteOfP1 L) hfin_nd hr0; omega

-- ============================================================================
-- Section 4: Universal 4-branch coincidence bounds (x^3, x^2, Redei R_3)
-- ============================================================================

def cubeMap (p : P1 α) : P1 α :=
  match p with | none => none | some x => some (F.cb x)

def sqMap (p : P1 α) : P1 α :=
  match p with | none => none | some x => some (F.sq x)

def redeiNum (k x : α) : α :=
  F.add (F.cb x) (F.mul (F.ofNat 3) (F.mul k x))

def redeiDen (k x : α) : α :=
  F.add (F.mul (F.ofNat 3) (F.sq x)) k

def redeiMap [DecidableEq α] (k : α) (p : P1 α) : P1 α :=
  match p with
  | none => none
  | some x =>
    let den := F.redeiDen k x
    if den = F.zero then none else some (F.mul (F.redeiNum k x) (F.inv den))

/-- Branch (1) & (3): For ANY field F (covers odd q == 2 mod 3 AND q = 3^m, m >= 2),
    x |-> x^3 agrees with every Mobius map h in PGL(2, F) at <= 4 points. -/
theorem cube_mobius_agree_le_4 [DecidableEq α] (h : Mobius α F)
    (L : List (P1 α)) (hnd : L.Nodup)
    (hagree : ∀ p ∈ L, F.cubeMap p = F.mobiusEval h p) :
    L.length ≤ 4 := by
  have hfin_nd := finiteOfP1_nodup hnd
  have hpoly : ∀ x, some x ∈ L →
      F.polyEval [F.neg h.b, F.neg h.a, F.zero, h.d, h.c] x = F.zero := by
    intro x hx
    have hag := hagree (some x) hx
    unfold cubeMap mobiusEval at hag
    by_cases hden : F.add (F.mul h.c x) h.d = F.zero
    · simp [hden] at hag
    · simp [hden] at hag
      have hm : F.mul (F.cb x) (F.add (F.mul h.c x) h.d) = F.add (F.mul h.a x) h.b := by
        have t := congrArg (fun u => F.mul u (F.add (F.mul h.c x) h.d)) hag
        rw [F.mul_assoc, F.inv_mul _ hden, F.mul_one] at t; exact t
      have h0 : F.sub (F.mul (F.cb x) (F.add (F.mul h.c x) h.d))
                      (F.add (F.mul h.a x) h.b) = F.zero :=
        (F.sub_eq_zero_iff _ _).mpr hm
      have heq : F.polyEval [F.neg h.b, F.neg h.a, F.zero, h.d, h.c] x =
                 F.sub (F.mul (F.cb x) (F.add (F.mul h.c x) h.d))
                       (F.add (F.mul h.a x) h.b) := by
        simp only [polyEval, cb, sub, F.left_distrib, F.neg_add_distrib, F.mul_neg,
                   F.mul_zero, F.add_zero, F.zero_add]
        ac_rfl
      rw [heq, h0]
  by_cases hc : h.c = F.zero
  · have hd := F.mobius_c_zero_d_ne_zero h hc
    have hr3 : ∀ x ∈ finiteOfP1 L, F.polyEval [F.neg h.b, F.neg h.a, F.zero, h.d] x = F.zero := by
      intro x hx
      obtain ⟨p, hp, hpx⟩ := List.mem_filterMap.mp hx
      cases p with
      | none => simp at hpx
      | some z =>
        have hzx : z = x := by simpa using hpx
        subst hzx
        have h0 := hpoly z hp
        simp only [polyEval] at h0 ⊢
        rw [hc, F.mul_zero, F.add_zero] at h0; exact h0
    have := F.eval3_roots_le_3 (F.neg h.b) (F.neg h.a) F.zero h.d hd (finiteOfP1 L) hfin_nd hr3
    have := length_le_finite_plus_one hnd
    omega
  · have hnone : none ∉ L := by
      intro hn; have hag := hagree none hn; simp [cubeMap, mobiusEval, hc] at hag
    have hr4 : ∀ x ∈ finiteOfP1 L, F.polyEval [F.neg h.b, F.neg h.a, F.zero, h.d, h.c] x = F.zero := by
      intro x hx
      obtain ⟨p, hp, hpx⟩ := List.mem_filterMap.mp hx
      cases p with
      | none => simp at hpx
      | some z =>
        have hzx : z = x := by simpa using hpx
        subst hzx; exact hpoly z hp
    rw [length_eq_finite_of_none_not_mem hnone]
    exact F.eval4_roots_le_4 (F.neg h.b) (F.neg h.a) F.zero h.d h.c hc (finiteOfP1 L) hfin_nd hr4

/-- Branch (4): For ANY field F (in particular q = 2^m, m >= 2, two-coset Frobenius union ONLY),
    x |-> x^2 agrees with every Mobius map h in PGL(2, F) at <= 3 points (min_dist >= q - 2 > q - 3). -/
theorem sq_mobius_agree_le_3 [DecidableEq α] (h : Mobius α F)
    (L : List (P1 α)) (hnd : L.Nodup)
    (hagree : ∀ p ∈ L, F.sqMap p = F.mobiusEval h p) :
    L.length ≤ 3 := by
  have hfin_nd := finiteOfP1_nodup hnd
  have hpoly : ∀ x, some x ∈ L → F.polyEval [F.neg h.b, F.neg h.a, h.d, h.c] x = F.zero := by
    intro x hx
    have hag := hagree (some x) hx
    unfold sqMap mobiusEval at hag
    by_cases hden : F.add (F.mul h.c x) h.d = F.zero
    · simp [hden] at hag
    · simp [hden] at hag
      have hm : F.mul (F.sq x) (F.add (F.mul h.c x) h.d) = F.add (F.mul h.a x) h.b := by
        have t := congrArg (fun u => F.mul u (F.add (F.mul h.c x) h.d)) hag
        rw [F.mul_assoc, F.inv_mul _ hden, F.mul_one] at t; exact t
      have h0 : F.sub (F.mul (F.sq x) (F.add (F.mul h.c x) h.d))
                      (F.add (F.mul h.a x) h.b) = F.zero :=
        (F.sub_eq_zero_iff _ _).mpr hm
      have heq : F.polyEval [F.neg h.b, F.neg h.a, h.d, h.c] x =
                 F.sub (F.mul (F.sq x) (F.add (F.mul h.c x) h.d))
                       (F.add (F.mul h.a x) h.b) := by
        simp only [polyEval, sq, sub, F.left_distrib, F.neg_add_distrib, F.mul_neg,
                   F.mul_zero, F.add_zero]
        ac_rfl
      rw [heq, h0]
  by_cases hc : h.c = F.zero
  · have hd := F.mobius_c_zero_d_ne_zero h hc
    have hr2 : ∀ x ∈ finiteOfP1 L, F.polyEval [F.neg h.b, F.neg h.a, h.d] x = F.zero := by
      intro x hx
      obtain ⟨p, hp, hpx⟩ := List.mem_filterMap.mp hx
      cases p with
      | none => simp at hpx
      | some z =>
        have hzx : z = x := by simpa using hpx
        subst hzx
        have h0 := hpoly z hp
        simp only [polyEval] at h0 ⊢
        rw [hc, F.mul_zero, F.add_zero] at h0; exact h0
    have := F.eval2_roots_le_2 (F.neg h.b) (F.neg h.a) h.d hd (finiteOfP1 L) hfin_nd hr2
    have := length_le_finite_plus_one hnd
    omega
  · have hnone : none ∉ L := by
      intro hn; have hag := hagree none hn; simp [sqMap, mobiusEval, hc] at hag
    have hr3 : ∀ x ∈ finiteOfP1 L, F.polyEval [F.neg h.b, F.neg h.a, h.d, h.c] x = F.zero := by
      intro x hx
      obtain ⟨p, hp, hpx⟩ := List.mem_filterMap.mp hx
      cases p with
      | none => simp at hpx
      | some z =>
        have hzx : z = x := by simpa using hpx
        subst hzx; exact hpoly z hp
    rw [length_eq_finite_of_none_not_mem hnone]
    exact F.eval3_roots_le_3 (F.neg h.b) (F.neg h.a) h.d h.c hc (finiteOfP1 L) hfin_nd hr3

/-- Exact affine Bezout identity proving gcd(X^3 + 3*k*X, 3*X^2 + k) = 1
    over ANY field with char != 2 and k != 0. -/
theorem redei_r3_bezout_identity (k x : α) :
    F.add (F.mul (F.neg (F.mul (F.ofNat 9) x)) (F.redeiNum k x))
          (F.mul (F.add (F.mul (F.ofNat 3) (F.sq x)) (F.mul (F.ofNat 8) k)) (F.redeiDen k x)) =
      F.mul (F.ofNat 8) (F.sq k) := by
  unfold redeiNum redeiDen cb sq
  have h9 : F.ofNat 9 = F.mul (F.ofNat 3) (F.ofNat 3) := by
    simp only [ofNat, F.left_distrib, F.right_distrib, F.one_mul]
    ac_rfl
  have h27 : F.mul (F.ofNat 9) (F.ofNat 3) = F.add (F.mul (F.ofNat 3) (F.ofNat 8)) (F.ofNat 3) := by
    simp only [ofNat, F.left_distrib, F.right_distrib, F.one_mul]
    ac_rfl
  have hx4 : F.mul (F.mul (F.ofNat 9) x) (F.mul x (F.mul x x)) =
             F.mul (F.mul (F.ofNat 3) (F.mul x x)) (F.mul (F.ofNat 3) (F.mul x x)) := by
    rw [h9]; ac_rfl
  have hx2 : F.mul (F.mul (F.ofNat 9) x) (F.mul (F.ofNat 3) (F.mul k x)) =
             F.add (F.mul (F.mul (F.ofNat 3) (F.mul x x)) k)
                   (F.mul (F.mul (F.ofNat 8) k) (F.mul (F.ofNat 3) (F.mul x x))) := by
    have t1 : F.mul (F.mul (F.ofNat 9) x) (F.mul (F.ofNat 3) (F.mul k x)) =
              F.mul (F.mul (F.ofNat 9) (F.ofNat 3)) (F.mul k (F.mul x x)) := by ac_rfl
    rw [t1, h27, F.right_distrib]
    have t2 : F.mul (F.ofNat 3) (F.mul k (F.mul x x)) =
              F.mul (F.mul (F.ofNat 3) (F.mul x x)) k := by ac_rfl
    have t3 : F.mul (F.mul (F.ofNat 3) (F.ofNat 8)) (F.mul k (F.mul x x)) =
              F.mul (F.mul (F.ofNat 8) k) (F.mul (F.ofNat 3) (F.mul x x)) := by ac_rfl
    rw [t2, t3]; ac_rfl
  have hlhs_exp :
      F.mul (F.neg (F.mul (F.ofNat 9) x)) (F.add (F.mul x (F.mul x x)) (F.mul (F.ofNat 3) (F.mul k x))) =
      F.neg (F.add (F.mul (F.mul (F.ofNat 3) (F.mul x x)) (F.mul (F.ofNat 3) (F.mul x x)))
                   (F.add (F.mul (F.mul (F.ofNat 3) (F.mul x x)) k)
                          (F.mul (F.mul (F.ofNat 8) k) (F.mul (F.ofNat 3) (F.mul x x))))) := by
    rw [F.neg_mul, F.left_distrib, hx4, hx2]
  have hrhs_exp :
      F.mul (F.add (F.mul (F.ofNat 3) (F.mul x x)) (F.mul (F.ofNat 8) k))
            (F.add (F.mul (F.ofNat 3) (F.mul x x)) k) =
      F.add (F.add (F.mul (F.mul (F.ofNat 3) (F.mul x x)) (F.mul (F.ofNat 3) (F.mul x x)))
                   (F.add (F.mul (F.mul (F.ofNat 3) (F.mul x x)) k)
                          (F.mul (F.mul (F.ofNat 8) k) (F.mul (F.ofNat 3) (F.mul x x)))))
            (F.mul (F.ofNat 8) (F.mul k k)) := by
    rw [F.right_distrib, F.left_distrib, F.left_distrib]
    have hD : F.mul (F.mul (F.ofNat 8) k) k = F.mul (F.ofNat 8) (F.mul k k) := by ac_rfl
    rw [hD]; ac_rfl
  rw [hlhs_exp, hrhs_exp, ← F.add_assoc, F.neg_add, F.zero_add]

theorem redei_r3_no_common_zero (k x : α) (h2 : F.ofNat 2 ≠ F.zero) (hk : k ≠ F.zero)
    (hnum : F.redeiNum k x = F.zero) (hden : F.redeiDen k x = F.zero) : False := by
  have hb := F.redei_r3_bezout_identity k x
  rw [hnum, hden, F.mul_zero, F.mul_zero, F.add_zero] at hb
  have h8 : F.ofNat 8 = F.mul (F.ofNat 2) (F.mul (F.ofNat 2) (F.ofNat 2)) := by
    simp only [ofNat, F.left_distrib, F.right_distrib, F.one_mul]; ac_rfl
  have h8_ne : F.ofNat 8 ≠ F.zero := by rw [h8]; exact F.mul_ne_zero h2 (F.mul_ne_zero h2 h2)
  exact F.mul_ne_zero h8_ne (F.mul_ne_zero hk hk) hb.symm

/-- Exact 5x5 Sylvester matrix determinant for cubic F and quadratic G. -/
def sylvesterDet5 (f3 f2 f1 f0 g2 g1 g0 : Int) : Int :=
  let det3 (a1 a2 a3 b1 b2 b3 c1 c2 c3 : Int) : Int :=
    a1 * (b2 * c3 - b3 * c2) - a2 * (b1 * c3 - b3 * c1) + a3 * (b1 * c2 - b2 * c1)
  let det4 (r00 r01 r02 r03 r10 r11 r12 r13 r20 r21 r22 r23 r30 r31 r32 r33 : Int) : Int :=
    r00 * det3 r11 r12 r13 r21 r22 r23 r31 r32 r33
    - r01 * det3 r10 r12 r13 r20 r22 r23 r30 r32 r33
    + r02 * det3 r10 r11 r13 r20 r21 r23 r30 r31 r33
    - r03 * det3 r10 r11 r12 r20 r21 r22 r30 r31 r32
  f3 * det4 f3 f2 f1 f0   g1 g0  0  0   g2 g1 g0  0    0 g2 g1 g0
  - f2 * det4  0 f2 f1 f0   g2 g0  0  0    0 g1 g0  0    0 g2 g1 g0
  + f1 * det4  0 f3 f1 f0   g2 g1  0  0    0 g2 g0  0    0  0 g1 g0
  - f0 * det4  0 f3 f2 f0   g2 g1 g0  0    0 g2 g1  0    0  0 g2 g0

/-- Exact homogeneous Sylvester resultant identity over Z[a, Z]:
    Res_X(X^3 + 3*a*X*Z^2, 3*X^2*Z + a*Z^3) = 64 * a^3 * Z^9
    (affine Z = 1: 64 * a^3 != 0 for char != 2 and a != 0). -/
theorem redei_r3_sylvester_resultant_eq (a z : Int) :
    sylvesterDet5 1 0 (3 * a * z * z) 0 (3 * z) 0 (a * z * z * z) =
      64 * a * a * a * z * z * z * z * z * z * z * z * z := by
  have hgen : ∀ (u v w : Int),
      sylvesterDet5 1 0 u 0 v 0 w = w * (w - u * v) * (w - u * v) := by
    intro u v w
    unfold sylvesterDet5; dsimp only
    simp only [Int.zero_mul, Int.mul_zero, Int.one_mul, Int.zero_add, Int.add_zero,
               Int.neg_zero, Int.neg_mul, Int.mul_neg, Int.neg_neg,
               Int.mul_add, Int.add_mul,
               Int.sub_eq_add_neg, Int.neg_add, Int.mul_assoc]
    have e2 : u * (v * (w * w)) = w * (w * (u * v)) := by ac_rfl
    have e3 : u * (w * (v * w)) = w * (u * (v * w)) := by ac_rfl
    have e4 : u * (u * (v * (v * w))) = w * (u * (v * (u * v))) := by ac_rfl
    rw [e2, e3, e4]
  rw [hgen]
  have hdiff : a * z * z * z - 3 * a * z * z * (3 * z) = -(8 * (a * z * z * z)) := by
    have h9 : 3 * a * z * z * (3 * z) = 9 * (a * z * z * z) := by ac_rfl
    omega
  rw [hdiff]
  simp only [Int.mul_neg, Int.neg_mul, Int.neg_neg]
  have : a * z * z * z * (8 * (a * z * z * z)) * (8 * (a * z * z * z)) =
         64 * a * a * a * z * z * z * z * z * z * z * z * z := by
    have h88 : (8 : Int) * 8 = 64 := by decide
    calc a * z * z * z * (8 * (a * z * z * z)) * (8 * (a * z * z * z))
        = (8 * 8) * (a * a * a * z * z * z * z * z * z * z * z * z) := by ac_rfl
      _ = 64 * (a * a * a * z * z * z * z * z * z * z * z * z) := by rw [h88]
      _ = 64 * a * a * a * z * z * z * z * z * z * z * z * z := by ac_rfl
  exact this

/-- Exact norm-1 torus cubing identity: in F[t]/(t^2 - k),
    (X + Z*t)^3 = (X^3 + 3*k*X*Z^2) + (3*X^2*Z + k*Z^3)*t. -/
theorem redei_r3_norm1_torus_cubing (k X Z : α) :
    let re (u v w y : α) := F.add (F.mul u w) (F.mul k (F.mul v y))
    let im (u v w y : α) := F.add (F.mul u y) (F.mul v w)
    let x2 := re X Z X Z
    let y2 := im X Z X Z
    re x2 y2 X Z = F.add (F.cb X) (F.mul (F.ofNat 3) (F.mul k (F.mul X (F.sq Z)))) ∧
    im x2 y2 X Z = F.add (F.mul (F.ofNat 3) (F.mul (F.sq X) Z)) (F.mul k (F.cb Z)) := by
  dsimp only
  simp only [cb, sq, ofNat, F.left_distrib, F.right_distrib, F.one_mul]
  constructor <;> ac_rfl

/-- Branch (2): For ANY field F with char != 2 and k != 0, Redei R_3 agrees with
    every Mobius map h in PGL(2, F) at <= 4 points (min_dist >= q - 3). -/
theorem redei_r3_mobius_agree_le_4 [DecidableEq α] (k : α) (h2 : F.ofNat 2 ≠ F.zero) (hk : k ≠ F.zero)
    (h : Mobius α F) (L : List (P1 α)) (hnd : L.Nodup)
    (hagree : ∀ p ∈ L, F.redeiMap k p = F.mobiusEval h p) :
    L.length ≤ 4 := by
  have hfin_nd := finiteOfP1_nodup hnd
  let three := F.ofNat 3
  let p4 := h.c
  let p3 := F.sub h.d (F.mul three h.a)
  let p2 := F.sub (F.mul h.c (F.mul three k)) (F.mul three h.b)
  let p1 := F.sub (F.mul h.d (F.mul three k)) (F.mul h.a k)
  let p0 := F.neg (F.mul h.b k)
  have hpoly : ∀ x, some x ∈ L → F.polyEval [p0, p1, p2, p3, p4] x = F.zero := by
    intro x hx
    have hag := hagree (some x) hx
    unfold redeiMap mobiusEval at hag
    have hm : F.mul (F.redeiNum k x) (F.add (F.mul h.c x) h.d) =
              F.mul (F.add (F.mul h.a x) h.b) (F.redeiDen k x) := by
      by_cases hgd : F.redeiDen k x = F.zero
      · by_cases hhd : F.add (F.mul h.c x) h.d = F.zero
        · rw [hgd, hhd, F.mul_zero, F.mul_zero]
        · simp [hgd, hhd] at hag
      · by_cases hhd : F.add (F.mul h.c x) h.d = F.zero
        · simp [hgd, hhd] at hag
        · simp [hgd, hhd] at hag
          have t := congrArg (fun u => F.mul (F.mul u (F.redeiDen k x)) (F.add (F.mul h.c x) h.d)) hag
          simp only [F.mul_assoc, F.inv_mul _ hgd, F.mul_one] at t
          rw [F.mul_comm (F.redeiDen k x) (F.add (F.mul h.c x) h.d),
              ← F.mul_assoc (F.inv _) (F.add (F.mul h.c x) h.d),
              F.inv_mul _ hhd, F.one_mul] at t
          exact t
    have h0 : F.sub (F.mul (F.redeiNum k x) (F.add (F.mul h.c x) h.d))
                    (F.mul (F.add (F.mul h.a x) h.b) (F.redeiDen k x)) = F.zero :=
      (F.sub_eq_zero_iff _ _).mpr hm
    have hlhs : F.sub (F.mul (F.redeiNum k x) (F.add (F.mul h.c x) h.d))
                      (F.mul (F.add (F.mul h.a x) h.b) (F.redeiDen k x)) =
                F.polyEval [p0, p1, p2, p3, p4] x := by
      simp only [redeiNum, redeiDen, polyEval, p0, p1, p2, p3, p4, three, cb, sq, sub,
                 F.left_distrib, F.right_distrib, F.mul_zero, F.add_zero,
                 F.neg_add_distrib, F.mul_neg]
      ac_rfl
    rw [← hlhs, h0]
  by_cases hc : h.c = F.zero
  · have hd := F.mobius_c_zero_d_ne_zero h hc
    have hr3 : ∀ x ∈ finiteOfP1 L, F.polyEval [p0, p1, p2, p3] x = F.zero := by
      intro x hx
      obtain ⟨p, hp, hpx⟩ := List.mem_filterMap.mp hx
      cases p with
      | none => simp at hpx
      | some z =>
        have hzx : z = x := by simpa using hpx
        subst hzx
        have h0 := hpoly z hp
        simp only [polyEval, p4] at h0 ⊢
        rw [hc, F.mul_zero, F.add_zero] at h0; exact h0
    have hnz : p1 ≠ F.zero ∨ p3 ≠ F.zero := by
      by_cases hp3 : p3 ≠ F.zero
      · exact Or.inr hp3
      · by_cases hp1 : p1 ≠ F.zero
        · exact Or.inl hp1
        · exfalso
          have hd_eq : h.d = F.mul three h.a := (F.sub_eq_zero_iff _ _).mp (Classical.not_not.mp hp3)
          have hp1_eq : F.mul h.d (F.mul three k) = F.mul h.a k :=
            (F.sub_eq_zero_iff _ _).mp (Classical.not_not.mp hp1)
          rw [hd_eq] at hp1_eq
          have h9 : F.mul three three = F.ofNat 9 := by
            change F.mul (F.ofNat 3) (F.ofNat 3) = F.ofNat 9
            simp only [ofNat, F.left_distrib, F.right_distrib, F.one_mul]; ac_rfl
          have h8ak : F.mul (F.ofNat 8) (F.mul h.a k) = F.zero := by
            have h9ak : F.mul (F.ofNat 9) (F.mul h.a k) = F.mul h.a k := by
              rw [← h9]
              have hre : F.mul (F.mul three three) (F.mul h.a k) =
                         F.mul (F.mul three h.a) (F.mul three k) := by ac_rfl
              rw [hre]; exact hp1_eq
            have hsplit : F.mul (F.ofNat 9) (F.mul h.a k) =
                          F.add (F.mul (F.ofNat 8) (F.mul h.a k)) (F.mul h.a k) := by
              change F.mul (F.add (F.ofNat 8) F.one) (F.mul h.a k) = _
              rw [F.right_distrib, F.one_mul]
            rw [hsplit] at h9ak
            have t := congrArg (fun u => F.add u (F.neg (F.mul h.a k))) h9ak
            rw [F.add_assoc, F.add_neg, F.add_zero] at t
            exact t
          have h8_ne : F.ofNat 8 ≠ F.zero := by
            have h8def : F.ofNat 8 = F.mul (F.ofNat 2) (F.mul (F.ofNat 2) (F.ofNat 2)) := by
              simp only [ofNat, F.left_distrib, F.right_distrib, F.one_mul]; ac_rfl
            rw [h8def]; exact F.mul_ne_zero h2 (F.mul_ne_zero h2 h2)
          have hak := F.mul_eq_zero_of_ne_left h8_ne h8ak
          cases F.mul_eq_zero hak with
          | inl ha0 => rw [ha0, F.mul_zero] at hd_eq; exact hd hd_eq
          | inr hk0 => exact hk hk0
    have hfin_le3 : (finiteOfP1 L).length ≤ 3 := by
      by_cases hp3 : p3 ≠ F.zero
      · exact F.eval3_roots_le_3 p0 p1 p2 p3 hp3 (finiteOfP1 L) hfin_nd hr3
      · have hp3z := Classical.not_not.mp hp3
        have hp1 : p1 ≠ F.zero := hnz.resolve_right (by exact fun h => h hp3z)
        have hr2 : ∀ x ∈ finiteOfP1 L, F.polyEval [p0, p1, p2] x = F.zero := by
          intro x hx; have h := hr3 x hx
          simp only [polyEval] at h ⊢; rw [hp3z, F.mul_zero, F.add_zero] at h; exact h
        by_cases hp2 : p2 ≠ F.zero
        · have := F.eval2_roots_le_2 p0 p1 p2 hp2 (finiteOfP1 L) hfin_nd hr2; omega
        · have hp2z := Classical.not_not.mp hp2
          have hr1 : ∀ x ∈ finiteOfP1 L, F.polyEval [p0, p1] x = F.zero := by
            intro x hx; have h := hr2 x hx
            simp only [polyEval] at h ⊢; rw [hp2z, F.mul_zero, F.add_zero] at h; exact h
          have := F.eval1_roots_le_1 p0 p1 hp1 (finiteOfP1 L) hfin_nd hr1; omega
    have := length_le_finite_plus_one hnd
    omega
  · have hnone : none ∉ L := by
      intro hn; have hag := hagree none hn; simp [redeiMap, mobiusEval, hc] at hag
    have hr4 : ∀ x ∈ finiteOfP1 L, F.polyEval [p0, p1, p2, p3, p4] x = F.zero := by
      intro x hx
      obtain ⟨p, hp, hpx⟩ := List.mem_filterMap.mp hx
      cases p with
      | none => simp at hpx
      | some z =>
        have hzx : z = x := by simpa using hpx
        subst hzx; exact hpoly z hp
    rw [length_eq_finite_of_none_not_mem hnone]
    exact F.eval4_roots_le_4 p0 p1 p2 p3 p4 hc (finiteOfP1 L) hfin_nd hr4

/-- Disjointness lemma: if g agrees with every Mobius map in PGL(2, F) at <= 4 points
    and P1(F) has at least 5 distinct elements (i.e., q >= 4), then g is not in PGL(2, F),
    so the two-coset union PGL(2, F) union g * PGL(2, F) has exact size 2 * |PGL(2, F)|. -/
theorem not_mobius_of_agree_le_4 [DecidableEq α] (g : P1 α → P1 α) (h : Mobius α F)
    (U : List (P1 α)) (hnd : U.Nodup) (hsize : 5 ≤ U.length)
    (hle : ∀ L : List (P1 α), L.Nodup → (∀ p ∈ L, g p = F.mobiusEval h p) → L.length ≤ 4) :
    ∃ p ∈ U, g p ≠ F.mobiusEval h p := by
  by_cases hall : ∀ p ∈ U, g p = F.mobiusEval h p
  · have h4 := hle U hnd hall; omega
  · have hex := Classical.not_forall.mp hall
    obtain ⟨p, hp⟩ := hex
    exact ⟨p, (Classical.not_imp.mp hp).1, (Classical.not_imp.mp hp).2⟩

end FieldData

-- ============================================================================
-- Section 5: Hamming distance left-invariance & cyclic order-3 coset reduction
-- ============================================================================

def hammingDist {n : Nat} (f g : Fin n → Fin n) : Nat :=
  (List.finRange n).countP (fun x => decide (f x ≠ g x))

theorem hammingDist_comp_left {n : Nat} (s f g : Fin n → Fin n)
    (hinj : ∀ x y, s x = s y → x = y) :
    hammingDist (fun x => s (f x)) (fun x => s (g x)) = hammingDist f g := by
  unfold hammingDist
  have hpred : (fun x => decide (s (f x) ≠ s (g x))) = (fun x => decide (f x ≠ g x)) := by
    funext x
    by_cases h : f x = g x
    · simp [h]
    · have hne : s (f x) ≠ s (g x) := fun hs => h (hinj _ _ hs)
      simp [h, hne]
  rw [hpred]

private theorem nodup_map_inj {β γ : Type} {f : β → γ} (hinj : ∀ x y, f x = f y → x = y)
    {L : List β} (hnd : L.Nodup) : (L.map f).Nodup := by
  induction L with
  | nil => simp
  | cons a rest ih =>
    have ha := (List.nodup_cons.mp hnd).1
    have hr := (List.nodup_cons.mp hnd).2
    simp only [List.map_cons]
    refine List.nodup_cons.mpr ⟨?_, ih hr⟩
    intro hmem
    obtain ⟨x, hx, hfx⟩ := List.mem_map.mp hmem
    exact ha (hinj x a hfx ▸ hx)

private theorem perm_of_nodup_same_mem {β : Type} [DecidableEq β] :
    ∀ (A B : List β), A.Nodup → B.Nodup → (∀ x, x ∈ A ↔ x ∈ B) → A.Perm B := by
  intro A
  induction A with
  | nil =>
    intro B _ _ hmem
    cases B with
    | nil => exact List.Perm.nil
    | cons b _ =>
      have hcontra : b ∈ ([] : List β) := (hmem b).mpr (List.Mem.head _)
      cases hcontra
  | cons a rest ih =>
    intro B hndA hndB hmem
    have ha_not : a ∉ rest := (List.nodup_cons.mp hndA).1
    have hrest_nd : rest.Nodup := (List.nodup_cons.mp hndA).2
    have ha_in_B : a ∈ B := (hmem a).mp (List.Mem.head _)
    have hpermB : B.Perm (a :: B.erase a) := List.perm_cons_erase ha_in_B
    have hBer_nd : (B.erase a).Nodup := (List.nodup_cons.mp (hpermB.nodup_iff.mp hndB)).2
    have hrest_mem : ∀ x, x ∈ rest ↔ x ∈ B.erase a := by
      intro x
      constructor
      · intro hx
        have hxa : x ≠ a := fun heq => ha_not (heq ▸ hx)
        exact (List.mem_erase_of_ne hxa).mpr ((hmem x).mp (List.Mem.tail _ hx))
      · intro hx
        have hxa : x ≠ a := fun heq => by
          subst heq; exact (List.nodup_cons.mp (hpermB.nodup_iff.mp hndB)).1 hx
        have hxB : x ∈ B := List.mem_of_mem_erase hx
        cases (hmem x).mpr hxB with
        | head => exact absurd rfl hxa
        | tail _ hr => exact hr
    exact (List.Perm.cons a (ih (B.erase a) hrest_nd hBer_nd hrest_mem)).trans hpermB.symm

theorem hammingDist_comp_right_perm {n : Nat} (f g t : Fin n → Fin n)
    (hbij : ∀ x y, t x = t y → x = y) (hsurj : ∀ y, ∃ x, t x = y) :
    hammingDist (fun x => f (t x)) (fun x => g (t x)) = hammingDist f g := by
  unfold hammingDist
  have hperm : ((List.finRange n).map t).Perm (List.finRange n) :=
    perm_of_nodup_same_mem ((List.finRange n).map t) (List.finRange n)
      (nodup_map_inj hbij (List.nodup_finRange n)) (List.nodup_finRange n)
      (fun y => ⟨fun _ => List.mem_finRange y,
                 fun _ => let ⟨x, hx⟩ := hsurj y; List.mem_map.mpr ⟨x, List.mem_finRange x, hx⟩⟩)
  have hmap : ((List.finRange n).map t).countP (fun y => decide (f y ≠ g y)) =
              (List.finRange n).countP (fun x => decide (f (t x) ≠ g (t x))) := by
    rw [List.countP_map]; rfl
  rw [← hmap]
  exact hperm.countP_eq (fun y => decide (f y ≠ g y))

/-- Hamming-isometry reduction for ANY order-3 outer element R (R^3 = id) over a subgroup G:
    If d(h, R) >= d_min for all h in G, then ALL 3 pairwise coset distances in
    G union R*G union R^2*G are >= d_min. -/
theorem cyclic_order3_coset_distance_reduction {n : Nat}
    (R : Fin n → Fin n)
    (hR3 : ∀ x, R (R (R x)) = x)
    (G : (Fin n → Fin n) → Prop)
    (hG_perm : ∀ h, G h → (∀ x y, h x = h y → x = y) ∧ (∀ y, ∃ x, h x = y))
    (hG_inv_mul : ∀ h1 h2, G h1 → G h2 → ∃ h, G h ∧ ∀ x, h (h2 x) = h1 x)
    (d_min : Nat)
    (hbase : ∀ h, G h → d_min ≤ hammingDist h R)
    (a b : Fin 3) (hab : a ≠ b)
    (h1 h2 : Fin n → Fin n) (hG1 : G h1) (hG2 : G h2) :
    let powR (k : Fin 3) (x : Fin n) : Fin n :=
      match k.val with | 0 => x | 1 => R x | _ => R (R x)
    d_min ≤ hammingDist (fun x => powR a (h1 x)) (fun x => powR b (h2 x)) := by
  have hR_inj : ∀ x y, R x = R y → x = y := by
    intro x y h; have := congrArg (fun u => R (R u)) h; rwa [hR3 x, hR3 y] at this
  have hR2_inj : ∀ x y, R (R x) = R (R y) → x = y :=
    fun x y h => hR_inj _ _ (hR_inj _ _ h)
  have hsym : ∀ f g : Fin n → Fin n, hammingDist f g = hammingDist g f := by
    intro f g; unfold hammingDist
    congr 1; funext x; by_cases h : f x = g x <;> simp [h, Ne.symm]
  have red : ∀ u v, G u → G v → d_min ≤ hammingDist u (fun x => R (v x)) := by
    intro u v hu hv
    obtain ⟨h, hGh, hmul⟩ := hG_inv_mul u v hu hv
    have hp := hG_perm v hv
    have heq : hammingDist u (fun x => R (v x)) = hammingDist h R := by
      have hfu : u = fun x => h (v x) := funext (fun x => (hmul x).symm)
      rw [hfu]
      exact hammingDist_comp_right_perm h R v hp.1 hp.2
    rw [heq]; exact hbase h hGh
  match a, b with
  | ⟨0, _⟩, ⟨0, _⟩ => exact absurd rfl hab
  | ⟨1, _⟩, ⟨1, _⟩ => exact absurd rfl hab
  | ⟨2, _⟩, ⟨2, _⟩ => exact absurd rfl hab
  | ⟨0, _⟩, ⟨1, _⟩ => dsimp only; exact red h1 h2 hG1 hG2
  | ⟨0, _⟩, ⟨2, _⟩ =>
    change d_min ≤ hammingDist h1 (fun x => R (R (h2 x)))
    have hL := hammingDist_comp_left R h1 (fun x => R (R (h2 x))) hR_inj
    have h3 : (fun x => R (R (R (h2 x)))) = h2 := funext (fun x => hR3 (h2 x))
    rw [h3, hsym] at hL; rw [← hL]; exact red h2 h1 hG2 hG1
  | ⟨1, _⟩, ⟨0, _⟩ => dsimp only; rw [hsym]; exact red h2 h1 hG2 hG1
  | ⟨1, _⟩, ⟨2, _⟩ =>
    change d_min ≤ hammingDist (fun x => R (h1 x)) (fun x => R (R (h2 x)))
    have hL := hammingDist_comp_left (fun x => R (R x)) (fun x => R (h1 x)) (fun x => R (R (h2 x))) hR2_inj
    have h3a : (fun x => R (R (R (h1 x)))) = h1 := funext (fun x => hR3 (h1 x))
    have h3b : (fun x => R (R (R (R (h2 x))))) = fun x => R (h2 x) := funext (fun x => hR3 (R (h2 x)))
    rw [h3a, h3b] at hL; rw [← hL]; exact red h1 h2 hG1 hG2
  | ⟨2, _⟩, ⟨0, _⟩ =>
    change d_min ≤ hammingDist (fun x => R (R (h1 x))) h2
    have hL := hammingDist_comp_left R (fun x => R (R (h1 x))) h2 hR_inj
    have h3 : (fun x => R (R (R (h1 x)))) = h1 := funext (fun x => hR3 (h1 x))
    rw [h3] at hL; rw [← hL]; exact red h1 h2 hG1 hG2
  | ⟨2, _⟩, ⟨1, _⟩ =>
    change d_min ≤ hammingDist (fun x => R (R (h1 x))) (fun x => R (h2 x))
    have hL := hammingDist_comp_left (fun x => R (R x)) (fun x => R (R (h1 x))) (fun x => R (h2 x)) hR2_inj
    have h3a : (fun x => R (R (R (R (h1 x))))) = fun x => R (h1 x) := funext (fun x => hR3 (R (h1 x)))
    have h3b : (fun x => R (R (R (h2 x)))) = h2 := funext (fun x => hR3 (h2 x))
    rw [h3a, h3b, hsym] at hL; rw [← hL]; exact red h2 h1 hG2 hG1

-- ============================================================================
-- Section 6: Concrete decide certificates (GF(25), GF(16), GF(81))
-- ============================================================================

private def gf25Add (u v : Nat) : Nat :=
  let a1 := u % 5; let b1 := u / 5
  let a2 := v % 5; let b2 := v / 5
  ((a1 + a2) % 5) + 5 * ((b1 + b2) % 5)

private def gf25Mul (u v : Nat) : Nat :=
  let a1 := u % 5; let b1 := u / 5
  let a2 := v % 5; let b2 := v / 5
  ((a1 * a2 + 2 * b1 * b2) % 5) + 5 * ((a1 * b2 + b1 * a2) % 5)

private def gf25Inv (u : Nat) : Nat :=
  match (List.range 25).find? (fun v => gf25Mul u v == 1) with
  | some v => v
  | none => 0

private def gf25R3 (p : Nat) : Nat :=
  if p >= 25 then 25
  else
    let x2 := gf25Mul p p
    let x3 := gf25Mul x2 p
    let num := gf25Add x3 (gf25Mul 3 (gf25Mul 5 p))
    let den := gf25Add (gf25Mul 3 x2) 5
    if den == 0 then 25 else gf25Mul num (gf25Inv den)

/-- alpha = 5 (t) is a quadratic non-residue in GF(25) = GF(5)[t]/(t^2 - 2). -/
theorem gf25_alpha5_nonsquare :
    (List.range 25).all (fun x => gf25Mul x x != 5) = true := by decide

/-- Redei R_3 with alpha = 5 is a bijection on P^1(GF(25)) (26 symbols). -/
theorem gf25_r3_bijection :
    let imgs := (List.range 26).map gf25R3
    (List.range 26).all (fun y => imgs.contains y) = true := by decide

/-- Sporadic GF(25) order-3 closure: R_3^3 = id on all 26 points of P^1(GF(25)),
    while R_3 != id and R_3^2 != id (3 distinct cosets of PGL(2,25)). -/
theorem gf25_r3_order3_eq_id :
    (List.range 26).all (fun x => gf25R3 (gf25R3 (gf25R3 x)) == x) = true ∧
    gf25R3 1 != 1 ∧
    gf25R3 (gf25R3 1) != 1 := by decide

private def gf16Mul (a b : Nat) : Nat :=
  let step (acc x i : Nat) : Nat × Nat :=
    let acc' := if (b >>> i) &&& 1 == 1 then acc ^^^ x else acc
    let x' := x <<< 1
    let x'' := if x' &&& 16 != 0 then x' ^^^ 19 else x'
    (acc', x'')
  let (a0, x0) := step 0 a 0
  let (a1, x1) := step a0 x0 1
  let (a2, x2) := step a1 x1 2
  let (a3, _)  := step a2 x2 3
  a3

private def gf16Pow4 (x : Nat) : Nat :=
  let x2 := gf16Mul x x
  gf16Mul x2 x2

/-- Counterexample: over GF(16), sigma^2(x) = x^4 fixes 5 points ({0,1,6,7,inf}),
    so min_dist(PGammaL(2,16)) = 12 < 13 = q - 3. Clause (4) uses the 2-coset union ONLY. -/
theorem gf16_sigma2_five_fixed_points :
    (List.range 16).countP (fun x => gf16Pow4 x == x) + 1 = 5 := by decide

private def gf81Mul (u v : Nat) : Nat :=
  let a0 := u % 3; let a1 := (u / 3) % 3; let a2 := (u / 9) % 3; let a3 := (u / 27) % 3
  let b0 := v % 3; let b1 := (v / 3) % 3; let b2 := (v / 9) % 3; let b3 := (v / 27) % 3
  let c0 := (a0 * b0) % 3
  let c1 := (a0 * b1 + a1 * b0) % 3
  let c2 := (a0 * b2 + a1 * b1 + a2 * b0) % 3
  let c3 := (a0 * b3 + a1 * b2 + a2 * b1 + a3 * b0) % 3
  let c4 := (a1 * b3 + a2 * b2 + a3 * b1) % 3
  let c5 := (a2 * b3 + a3 * b2) % 3
  let c6 := (a3 * b3) % 3
  let d0 := c0 + c4
  let d1 := c1 + 2 * c4 + c5
  let d2 := c2 + 2 * c5 + c6
  let d3 := c3 + 2 * c6
  (d0 % 3) + 3 * (d1 % 3) + 9 * (d2 % 3) + 27 * (d3 % 3)

private def gf81Pow9 (x : Nat) : Nat :=
  let x3 := gf81Mul x (gf81Mul x x)
  gf81Mul x3 (gf81Mul x3 x3)

/-- Counterexample: over GF(81), sigma^2(x) = x^9 fixes 10 points (GF(9) union {inf}),
    so min_dist(PGammaL(2,81)) = 72 < 78 = q - 3. Clause (3) uses the 2-coset union ONLY. -/
theorem gf81_sigma2_ten_fixed_points :
    (List.range 81).countP (fun x => gf81Pow9 x == x) + 1 = 10 := by decide

end UniversalTorusCubing
