/-!
# Universal Sharp Circuit-Rank Threshold for Holographic Bell-Extractability (All N ≥ 2)

Zero-dependency, zero-`sorry` Lean 4 formalization generalizing Theorem (15) / Appendix A of
X.-X. Ju & B. Czech, *Not All Holographic Entropy Inequalities Are Free of Area Law Ultraviolet
Divergences* (arXiv:2611.21726, Nov 2026) from trees (`b₁ = 0`) to ALL finite graphs whose
minimal entanglement wedge `E_min(AB)` contains an `(A,B)`-bridging component `W` of circuit
rank `b₁(W) ≤ 1` (trees and unicyclic graphs), regardless of the party count `N ≥ 2`, arbitrary
positive integer weights, arbitrary boundary-vertex multiplicities/degrees, and arbitrary
higher-genus bulk topology outside `W`.

## Main Theorems Proved (Zero `sorry`, Zero External Dependencies)
1. `cutWeight_submodular`: Submodularity of the graph cut function on arbitrary `WeightedGraph n c`.
2. `entanglement_wedge_nesting` (Lemma L4): Inclusion-minimal minimum `AB`-cut `X = E_min(AB)`
   satisfies `X ⊆ Y` for every minimum `ABK`-cut `Y`.
3. `no_deg1_component` (Lemma B): If `D(W)` has no directed `A → B` path, then no connected
   component `C` of `W[R]` or `W[S]` has `|∂_W(C, W \ C)| = 1`.
4. `deg2_component_supermodular` & `not_all_deg2` (Lemmas C & D): By supermodularity of
   `f(U) = W(U, V \ X) - W(U, C \ U)`, it is impossible for every component `C` of `W[R]` and
   `W[S]` to have `|∂_W(C, W \ C)| = 2`.
5. `unicyclic_ew_exists_L3_L4_path`: Every `(A,B)`-bridging connected component `W` of `E_min(AB)`
   with `b₁(W) ≤ 1` (`2|E(W)| ≤ 2|V(W)|`) admits a simple `A`-to-`B` path `P` in `W` crossed
   EXACTLY ONCE by every minimum `AK`-cut (L3) and ZERO times by every minimum `ABK`-cut (L4).
6. `exact_integer_extraction_step`: Scaling `G` by `M = |P| + 1` and subtracting `1` on each edge
   of `P` yields `entropy (M*G - 1_P) S + bell(A,B)(S) = M * entropy G S` for EVERY region `S`.
7. `unicyclic_ew_cannot_saturate_non_superbalanced`: Consequently, NO graph with an `(A,B)`-bridging
   component `W ⊆ E_min(AB)` of circuit rank `b₁(W) ≤ 1` can saturate ANY valid holographic
   entropy inequality `e` with `⟨b_AB, e⟩ > 0` — proving `b₁(E_min(AB)) ≥ 2` is strictly necessary
   for ALL `N ≥ 2`.
-/

namespace HolographicUnicyclic

/-! ## Section 1: Finite Sums and Counts over `Fin n` -/

def sumFin : (n : Nat) → (Fin n → Int) → Int
  | 0, _ => 0
  | n + 1, f => sumFin n (fun i => f i.castSucc) + f (Fin.last n)

def countFin : (n : Nat) → (Fin n → Bool) → Nat
  | 0, _ => 0
  | n + 1, P => countFin n (fun i => P i.castSucc) + (if P (Fin.last n) then 1 else 0)

theorem sumFin_zero (n : Nat) : sumFin n (fun _ => 0) = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => simp [sumFin, ih]

theorem sumFin_congr {n : Nat} {f g : Fin n → Int} (h : ∀ i, f i = g i) :
    sumFin n f = sumFin n g := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp [sumFin]
    rw [ih (fun i => h i.castSucc), h (Fin.last n)]

theorem sumFin_add {n : Nat} (f g : Fin n → Int) :
    sumFin n (fun i => f i + g i) = sumFin n f + sumFin n g := by
  induction n with
  | zero => simp [sumFin]
  | succ n ih =>
    simp [sumFin, ih]
    omega

theorem sumFin_sub {n : Nat} (f g : Fin n → Int) :
    sumFin n (fun i => f i - g i) = sumFin n f - sumFin n g := by
  induction n with
  | zero => simp [sumFin]
  | succ n ih =>
    simp [sumFin, ih]
    omega

theorem sumFin_mul {n : Nat} (k : Int) (f : Fin n → Int) :
    sumFin n (fun i => k * f i) = k * sumFin n f := by
  induction n with
  | zero => simp [sumFin]
  | succ n ih =>
    simp [sumFin, ih, Int.mul_add]

theorem sumFin_le {n : Nat} {f g : Fin n → Int} (h : ∀ i, f i ≤ g i) :
    sumFin n f ≤ sumFin n g := by
  induction n with
  | zero => simp [sumFin]
  | succ n ih =>
    simp [sumFin]
    have h1 := ih (fun i => h i.castSucc)
    have h2 := h (Fin.last n)
    omega

theorem sumFin_nonneg {n : Nat} {f : Fin n → Int} (h : ∀ i, 0 ≤ f i) :
    0 ≤ sumFin n f := by
  have := sumFin_le (f := fun _ => (0 : Int)) (g := f) h
  simpa [sumFin_zero] using this

theorem sumFin_comm {n m : Nat} (f : Fin n → Fin m → Int) :
    sumFin n (fun i => sumFin m (fun j => f i j)) =
    sumFin m (fun j => sumFin n (fun i => f i j)) := by
  induction n with
  | zero =>
    simp [sumFin]
    symm
    exact sumFin_zero m
  | succ n ih =>
    simp [sumFin]
    rw [ih (fun i j => f i.castSucc j)]
    rw [← sumFin_add]

theorem fin_castSucc_ne_last {n : Nat} (i : Fin n) : i.castSucc ≠ Fin.last n := by
  intro h
  have hv := congrArg Fin.val h
  simp [Fin.castSucc, Fin.last] at hv
  omega

theorem sumFin_ite_eq {n : Nat} (a : Fin n) (c : Int) :
    sumFin n (fun i => if i = a then c else 0) = c := by
  induction n with
  | zero => exact Fin.elim0 a
  | succ n ih =>
    simp [sumFin]
    refine Fin.lastCases ?_ ?_ a
    · have h0 : sumFin n (fun i : Fin n => if i.castSucc = Fin.last n then c else 0) = 0 := by
        rw [sumFin_congr (g := fun _ => 0)]
        · exact sumFin_zero n
        · intro i
          have hne := fin_castSucc_ne_last i
          simp [hne]
      simp [h0]
    · intro a'
      have hne : Fin.last n ≠ a'.castSucc := (fin_castSucc_ne_last a').symm
      have hcongr : sumFin n (fun i : Fin n => if i.castSucc = a'.castSucc then c else 0) =
                    sumFin n (fun i : Fin n => if i = a' then c else 0) := by
        apply sumFin_congr
        intro i
        by_cases h : i = a'
        · subst h; simp
        · have h' : i.castSucc ≠ a'.castSucc := fun heq => h (Fin.castSucc_inj.mp heq)
          simp [h, h']
      rw [hcongr, ih a']
      simp [hne]

theorem countFin_congr {n : Nat} {P Q : Fin n → Bool} (h : ∀ i, P i = Q i) :
    countFin n P = countFin n Q := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp [countFin, ih (fun i => h i.castSucc), h (Fin.last n)]

theorem countFin_false (n : Nat) : countFin n (fun _ => false) = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => simp [countFin, ih]

theorem countFin_le {n : Nat} {P Q : Fin n → Bool} (h : ∀ i, P i = true → Q i = true) :
    countFin n P ≤ countFin n Q := by
  induction n with
  | zero => simp [countFin]
  | succ n ih =>
    simp [countFin]
    have h1 := ih (fun i hi => h i.castSucc hi)
    cases hp : P (Fin.last n)
    · cases hq : Q (Fin.last n) <;> simp <;> omega
    · have hq := h (Fin.last n) hp
      simp [hq]; omega

theorem countFin_lt {n : Nat} {P Q : Fin n → Bool}
    (hle : ∀ i, P i = true → Q i = true)
    (hlt : ∃ i, P i = false ∧ Q i = true) :
    countFin n P < countFin n Q := by
  induction n with
  | zero =>
    obtain ⟨i, _⟩ := hlt
    exact Fin.elim0 i
  | succ n ih =>
    simp [countFin]
    obtain ⟨i, hpi, hqi⟩ := hlt
    refine Fin.lastCases ?_ ?_ i hpi hqi
    · intro hpl hql
      have h1 := countFin_le (fun j hj => hle j.castSucc hj)
      simp [hpl, hql]; omega
    · intro i' hpi' hqi'
      have h1 := ih (fun j hj => hle j.castSucc hj) ⟨i', hpi', hqi'⟩
      cases hp : P (Fin.last n)
      · cases hq : Q (Fin.last n) <;> simp <;> omega
      · have hq := hle (Fin.last n) hp
        simp [hq]; omega

theorem countFin_pos_of_exists {n : Nat} {P : Fin n → Bool} (h : ∃ i, P i = true) :
    0 < countFin n P := by
  have hlt := countFin_lt (P := fun _ => false) (Q := P) (by intro _ hc; cases hc)
    (by obtain ⟨i, hi⟩ := h; exact ⟨i, rfl, hi⟩)
  simpa [countFin_false] using hlt

theorem countFin_disjoint_or {n : Nat} {P Q : Fin n → Bool}
    (hdisj : ∀ i, ¬(P i = true ∧ Q i = true)) :
    countFin n (fun i => P i || Q i) = countFin n P + countFin n Q := by
  induction n with
  | zero => simp [countFin]
  | succ n ih =>
    simp [countFin]
    have h1 := ih (fun i => hdisj i.castSucc)
    have hd := hdisj (Fin.last n)
    cases hp : P (Fin.last n) <;> cases hq : Q (Fin.last n) <;> simp_all <;> omega

theorem countFin_eq_sumFin {n : Nat} (P : Fin n → Bool) :
    (countFin n P : Int) = sumFin n (fun i => if P i then 1 else 0) := by
  induction n with
  | zero => simp [countFin, sumFin]
  | succ n ih =>
    simp [countFin, sumFin, ← ih]
    cases P (Fin.last n) <;> simp <;> omega

def sumFinNat : (n : Nat) → (Fin n → Nat) → Nat
  | 0, _ => 0
  | n + 1, f => sumFinNat n (fun i => f i.castSucc) + f (Fin.last n)

theorem sumFinNat_zero (n : Nat) : sumFinNat n (fun _ => 0) = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => simp [sumFinNat, ih]

theorem sumFinNat_congr {n : Nat} {f g : Fin n → Nat} (h : ∀ i, f i = g i) :
    sumFinNat n f = sumFinNat n g := by
  induction n with
  | zero => rfl
  | succ n ih => simp [sumFinNat, ih (fun i => h i.castSucc), h (Fin.last n)]

theorem sumFinNat_add {n : Nat} (f g : Fin n → Nat) :
    sumFinNat n (fun i => f i + g i) = sumFinNat n f + sumFinNat n g := by
  induction n with
  | zero => simp [sumFinNat]
  | succ n ih => simp [sumFinNat, ih]; omega

theorem sumFinNat_le {n : Nat} {f g : Fin n → Nat} (h : ∀ i, f i ≤ g i) :
    sumFinNat n f ≤ sumFinNat n g := by
  induction n with
  | zero => simp [sumFinNat]
  | succ n ih =>
    have h1 := ih (fun i => h i.castSucc)
    have h2 := h (Fin.last n)
    simp [sumFinNat]; omega

theorem sumFinNat_lt {n : Nat} {f g : Fin n → Nat}
    (hle : ∀ i, f i ≤ g i) (hlt : ∃ i, f i < g i) :
    sumFinNat n f < sumFinNat n g := by
  induction n with
  | zero => obtain ⟨i, _⟩ := hlt; exact Fin.elim0 i
  | succ n ih =>
    simp [sumFinNat]
    obtain ⟨i, hi⟩ := hlt
    refine Fin.lastCases ?_ ?_ i hi
    · intro hlast
      have h1 := sumFinNat_le (fun j => hle j.castSucc)
      omega
    · intro i' hi'
      have h1 := ih (fun j => hle j.castSucc) ⟨i', hi'⟩
      have h2 := hle (Fin.last n)
      omega

theorem sumFinNat_comm {n m : Nat} (f : Fin n → Fin m → Nat) :
    sumFinNat n (fun i => sumFinNat m (fun j => f i j)) =
    sumFinNat m (fun j => sumFinNat n (fun i => f i j)) := by
  induction n with
  | zero => simp [sumFinNat, sumFinNat_zero]
  | succ n ih =>
    simp [sumFinNat, ih (fun i j => f i.castSucc j), ← sumFinNat_add]

theorem sumFinNat_ite_eq {n : Nat} (a : Fin n) (c : Nat) :
    sumFinNat n (fun i => if i = a then c else 0) = c := by
  induction n with
  | zero => exact Fin.elim0 a
  | succ n ih =>
    simp [sumFinNat]
    refine Fin.lastCases ?_ ?_ a
    · have h0 : sumFinNat n (fun i : Fin n => if i.castSucc = Fin.last n then c else 0) = 0 := by
        rw [sumFinNat_congr (g := fun _ => 0)]
        · exact sumFinNat_zero n
        · intro i; simp [fin_castSucc_ne_last i]
      simp [h0]
    · intro a'
      have hne : Fin.last n ≠ a'.castSucc := (fin_castSucc_ne_last a').symm
      have hcongr : sumFinNat n (fun i : Fin n => if i.castSucc = a'.castSucc then c else 0) =
                    sumFinNat n (fun i : Fin n => if i = a' then c else 0) := by
        apply sumFinNat_congr; intro i
        by_cases h : i = a'
        · subst h; simp
        · have h' : i.castSucc ≠ a'.castSucc := fun heq => h (Fin.castSucc_inj.mp heq)
          simp [h, h']
      rw [hcongr, ih a']; simp [hne]

theorem countFin_eq_sumFinNat {n : Nat} (P : Fin n → Bool) :
    countFin n P = sumFinNat n (fun i => if P i then 1 else 0) := by
  induction n with
  | zero => rfl
  | succ n ih => simp [countFin, sumFinNat, ih]

/-! ## Section 2: Weighted Holographic Graphs, Cuts, and Submodularity -/

structure WeightedGraph (n c : Nat) where
  w : Fin n → Fin n → Int
  w_sym : ∀ u v, w u v = w v u
  w_self : ∀ u, w u u = 0
  w_nonneg : ∀ u v, 0 ≤ w u v
  bdy : Fin n → Option (Fin c)

namespace WeightedGraph

variable {n c : Nat} (G : WeightedGraph n c)

/-- Edge indicator: `true` iff `0 < G.w u v`. -/
def hasEdge (u v : Fin n) : Bool := decide (0 < G.w u v)

theorem hasEdge_sym (u v : Fin n) : G.hasEdge u v = G.hasEdge v u := by
  simp [hasEdge, G.w_sym u v]

theorem hasEdge_self (u : Fin n) : G.hasEdge u u = false := by
  simp [hasEdge, G.w_self u]

/-- Total weight of edges with one endpoint in `A` and the other in `B`. -/
def edgeSum (A B : Fin n → Bool) : Int :=
  sumFin n (fun u => sumFin n (fun v => if A u && B v then G.w u v else 0))

theorem edgeSum_sym (A B : Fin n → Bool) : G.edgeSum A B = G.edgeSum B A := by
  unfold edgeSum
  rw [sumFin_comm]
  apply sumFin_congr; intro v
  apply sumFin_congr; intro u
  rw [G.w_sym u v, Bool.and_comm]

theorem edgeSum_nonneg (A B : Fin n → Bool) : 0 ≤ G.edgeSum A B := by
  apply sumFin_nonneg; intro u
  apply sumFin_nonneg; intro v
  cases A u <;> cases B v <;> simp [G.w_nonneg u v]

theorem edgeSum_congr {A₁ A₂ B₁ B₂ : Fin n → Bool}
    (hA : ∀ u, A₁ u = A₂ u) (hB : ∀ v, B₁ v = B₂ v) :
    G.edgeSum A₁ B₁ = G.edgeSum A₂ B₂ := by
  unfold edgeSum
  apply sumFin_congr; intro u
  apply sumFin_congr; intro v
  rw [hA u, hB v]

/-- Cut weight `c(Y) = edgeSum Y (V \ Y)` counts each undirected edge crossing `Y` exactly once. -/
def cutWeight (Y : Fin n → Bool) : Int :=
  G.edgeSum Y (fun v => !Y v)

/-- Submodularity of the graph cut function: `c(X ∩ Y) + c(X ∪ Y) ≤ c(X) + c(Y)`. -/
theorem cutWeight_submodular (X Y : Fin n → Bool) :
    G.cutWeight (fun u => X u && Y u) + G.cutWeight (fun u => X u || Y u) ≤
    G.cutWeight X + G.cutWeight Y := by
  unfold cutWeight edgeSum
  rw [← sumFin_add, ← sumFin_add]
  apply sumFin_le; intro u
  rw [← sumFin_add, ← sumFin_add]
  apply sumFin_le; intro v
  have hw := G.w_nonneg u v
  cases hxu : X u <;> cases hxv : X v <;> cases hyu : Y u <;> cases hyv : Y v <;> simp_all <;> omega

/-- Exact change in cut weight when removing `T ⊆ X` from `X`:
    `c(X \ T) - c(X) = W(T, X \ T) - W(T, V \ X)`. -/
theorem cutWeight_diff (X T : Fin n → Bool) (hTX : ∀ u, T u = true → X u = true) :
    G.cutWeight (fun u => X u && !T u) - G.cutWeight X =
    G.edgeSum T (fun v => X v && !T v) - G.edgeSum T (fun v => !X v) := by
  have hsym : G.edgeSum (fun u => X u && !T u) T = G.edgeSum T (fun v => X v && !T v) :=
    G.edgeSum_sym _ _
  unfold cutWeight edgeSum at *
  rw [← hsym, ← sumFin_sub, ← sumFin_sub]
  apply sumFin_congr; intro u
  rw [← sumFin_sub, ← sumFin_sub]
  apply sumFin_congr; intro v
  cases htu : T u <;> cases htv : T v <;> cases hxu : X u <;> cases hxv : X v
  all_goals try (have := hTX u htu; simp_all)
  all_goals try (have := hTX v htv; simp_all)
  all_goals simp_all <;> omega

/-- Exact change in cut weight when adding `Z` (disjoint from `Y`) to `Y`:
    `c(Y ∪ Z) - c(Y) = W(Z, V \ (Y ∪ Z)) - W(Z, Y)`. -/
theorem cutWeight_union (Y Z : Fin n → Bool) (hdisj : ∀ u, Z u = true → Y u = false) :
    G.cutWeight (fun u => Y u || Z u) - G.cutWeight Y =
    G.edgeSum Z (fun v => !(Y v || Z v)) - G.edgeSum Z Y := by
  have hsym : G.edgeSum Y Z = G.edgeSum Z Y := G.edgeSum_sym Y Z
  unfold cutWeight edgeSum at *
  rw [← hsym, ← sumFin_sub, ← sumFin_sub]
  apply sumFin_congr; intro u
  rw [← sumFin_sub, ← sumFin_sub]
  apply sumFin_congr; intro v
  cases hzu : Z u <;> cases hzv : Z v <;> cases hyu : Y u <;> cases hyv : Y v
  all_goals try (have := hdisj u hzu; simp_all)
  all_goals try (have := hdisj v hzv; simp_all)
  all_goals simp_all <;> omega

/-- Supermodularity of `f_C(U) = W(U, B) - W(U, C \ U)` for `U₁, U₂ ⊆ C`! -/
theorem supermodular_interior (C B U₁ U₂ : Fin n → Bool)
    (h1 : ∀ u, U₁ u = true → C u = true)
    (h2 : ∀ u, U₂ u = true → C u = true) :
    (G.edgeSum U₁ B - G.edgeSum U₁ (fun v => C v && !U₁ v)) +
    (G.edgeSum U₂ B - G.edgeSum U₂ (fun v => C v && !U₂ v)) ≤
    (G.edgeSum (fun u => U₁ u && U₂ u) B - G.edgeSum (fun u => U₁ u && U₂ u) (fun v => C v && !(U₁ v && U₂ v))) +
    (G.edgeSum (fun u => U₁ u || U₂ u) B - G.edgeSum (fun u => U₁ u || U₂ u) (fun v => C v && !(U₁ v || U₂ v))) := by
  have hmod : G.edgeSum U₁ B + G.edgeSum U₂ B =
      G.edgeSum (fun u => U₁ u && U₂ u) B + G.edgeSum (fun u => U₁ u || U₂ u) B := by
    unfold edgeSum
    rw [← sumFin_add, ← sumFin_add]
    apply sumFin_congr; intro u
    rw [← sumFin_add, ← sumFin_add]
    apply sumFin_congr; intro v
    cases hu1 : U₁ u <;> cases hu2 : U₂ u <;> cases hbv : B v <;> simp_all <;> omega
  have hsub : G.edgeSum (fun u => U₁ u && U₂ u) (fun v => C v && !(U₁ v && U₂ v)) +
      G.edgeSum (fun u => U₁ u || U₂ u) (fun v => C v && !(U₁ v || U₂ v)) ≤
      G.edgeSum U₁ (fun v => C v && !U₁ v) + G.edgeSum U₂ (fun v => C v && !U₂ v) := by
    unfold edgeSum
    rw [← sumFin_add, ← sumFin_add]
    apply sumFin_le; intro u
    rw [← sumFin_add, ← sumFin_add]
    apply sumFin_le; intro v
    have hw := G.w_nonneg u v
    cases hu1 : U₁ u <;> cases hu2 : U₂ u <;> cases hv1 : U₁ v <;> cases hv2 : U₂ v <;> cases hcv : C v
    all_goals try (have := h1 v hv1; simp_all)
    all_goals try (have := h2 v hv2; simp_all)
    all_goals simp_all <;> omega
  omega

/-- Homology condition: cut `Y` agrees with region `S : Fin c → Bool` on all boundary vertices. -/
def Homologous (S : Fin c → Bool) (Y : Fin n → Bool) : Prop :=
  ∀ u k, G.bdy u = some k → Y u = S k

/-- `Y` is a minimum `S`-homologous cut. -/
def IsMinCut (S : Fin c → Bool) (Y : Fin n → Bool) : Prop :=
  G.Homologous S Y ∧ ∀ Z, G.Homologous S Z → G.cutWeight Y ≤ G.cutWeight Z

/-- `X` is an inclusion-minimal (minimum-cardinality) minimum `S`-cut. -/
def IsMinimalMinCut (S : Fin c → Bool) (X : Fin n → Bool) : Prop :=
  G.IsMinCut S X ∧ ∀ Z, G.IsMinCut S Z → countFin n X ≤ countFin n Z

/-- Every non-empty boundary-free subset `T ⊆ X` of a minimum-cardinality minimum `S`-cut `X`
    satisfies `W(T, X \ T) > W(T, V \ X)`. -/
theorem minimalMinCut_strict_interior {S : Fin c → Bool} {X T : Fin n → Bool}
    (hX : G.IsMinimalMinCut S X)
    (hTX : ∀ u, T u = true → X u = true)
    (hTbdy : ∀ u, T u = true → G.bdy u = none)
    (hne : ∃ u, T u = true) :
    G.edgeSum T (fun v => !X v) < G.edgeSum T (fun v => X v && !T v) := by
  let X' : Fin n → Bool := fun u => X u && !T u
  have hhom : G.Homologous S X' := by
    intro u k hbu
    have htu : T u = false := by
      cases ht : T u
      · rfl
      · have := hTbdy u ht; simp_all
    simp [X', htu, hX.1.1 u k hbu]
  have hlt_card : countFin n X' < countFin n X := by
    apply countFin_lt
    · intro u hu; simp [X'] at hu; exact hu.1
    · obtain ⟨u, hu⟩ := hne
      exact ⟨u, by simp [X', hu], hTX u hu⟩
  have hgt_w : G.cutWeight X < G.cutWeight X' := by
    have hle := hX.1.2 X' hhom
    by_cases heq : G.cutWeight X' = G.cutWeight X
    · have hmin' : G.IsMinCut S X' := ⟨hhom, fun Z hZ => by rw [heq]; exact hX.1.2 Z hZ⟩
      have hcard := hX.2 X' hmin'
      omega
    · omega
  have hdiff := G.cutWeight_diff X T hTX
  change G.cutWeight X' - G.cutWeight X = _ at hdiff
  omega

/-- Entanglement Wedge Nesting (Lemma L4): If `S₁ ⊆ S₂` (pointwise on colors), `X` is a
    minimum-cardinality minimum `S₁`-cut, and `Y` is ANY minimum `S₂`-cut, then `X ⊆ Y`! -/
theorem entanglement_wedge_nesting {S₁ S₂ : Fin c → Bool} {X Y : Fin n → Bool}
    (hS : ∀ k, S₁ k = true → S₂ k = true)
    (hX : G.IsMinimalMinCut S₁ X)
    (hY : G.IsMinCut S₂ Y) :
    ∀ u, X u = true → Y u = true := by
  let XintY : Fin n → Bool := fun u => X u && Y u
  let XuniY : Fin n → Bool := fun u => X u || Y u
  have hhom_int : G.Homologous S₁ XintY := by
    intro u k hbu
    have hx := hX.1.1 u k hbu
    have hy := hY.1 u k hbu
    simp [XintY, hx, hy]
    cases hs1 : S₁ k
    · simp
    · simp [hS k hs1]
  have hhom_uni : G.Homologous S₂ XuniY := by
    intro u k hbu
    have hx := hX.1.1 u k hbu
    have hy := hY.1 u k hbu
    simp [XuniY, hx, hy]
    cases hs1 : S₁ k
    · simp
    · simp [hS k hs1]
  have hle1 := hX.1.2 XintY hhom_int
  have hle2 := hY.2 XuniY hhom_uni
  have hsub := G.cutWeight_submodular X Y
  change G.cutWeight XintY + G.cutWeight XuniY ≤ G.cutWeight X + G.cutWeight Y at hsub
  have heq_int : G.cutWeight XintY = G.cutWeight X := by omega
  have hmin_int : G.IsMinCut S₁ XintY := ⟨hhom_int, fun Z hZ => by rw [heq_int]; exact hX.1.2 Z hZ⟩
  have hcard := hX.2 XintY hmin_int
  intro u hxu
  cases hyu : Y u
  · exfalso
    have hlt : countFin n XintY < countFin n X := by
      apply countFin_lt
      · intro v hv; simp [XintY] at hv; exact hv.1
      · exact ⟨u, by simp [XintY, hyu], hxu⟩
    omega
  · rfl

end WeightedGraph

/-! ## Section 3: Directed Preorder `D(W)`, Lemmas B–D, and the Universal Unicyclic Theorem -/

namespace WeightedGraph

variable {n c : Nat} (G : WeightedGraph n c)

section UnicyclicProof
open Classical

/-- Helper: a `0/1` `sumFinNat` equals `0` iff all terms are `false`. -/
theorem countFin_eq_zero_iff {m : Nat} {P : Fin m → Bool} :
    countFin m P = 0 ↔ ∀ i, P i = false := by
  induction m with
  | zero => simp [countFin]
  | succ m ih =>
    simp [countFin]
    constructor
    · intro h i
      refine Fin.lastCases ?_ ?_ i
      · cases hp : P (Fin.last m) <;> simp_all
      · intro j
        have h0 : countFin m (fun k => P k.castSucc) = 0 := by omega
        exact (ih.mp h0) j
    · intro h
      have h1 : countFin m (fun k => P k.castSucc) = 0 := ih.mpr (fun j => h j.castSucc)
      have h2 := h (Fin.last m)
      simp [h1, h2]

/-- Helper: double `countFin` over `Fin n × Fin n`. -/
def countPairs (P : Fin n → Fin n → Bool) : Nat :=
  sumFinNat n (fun u => countFin n (fun v => P u v))

theorem countPairs_congr {P Q : Fin n → Fin n → Bool} (h : ∀ u v, P u v = Q u v) :
    countPairs P = countPairs Q := by
  unfold countPairs
  apply sumFinNat_congr; intro u
  apply countFin_congr; intro v
  exact h u v

theorem countPairs_sym (P : Fin n → Fin n → Bool) :
    countPairs (fun u v => P v u) = countPairs P := by
  unfold countPairs
  simp only [countFin_eq_sumFinNat]
  exact sumFinNat_comm (fun u v => if P v u then 1 else 0)

theorem countPairs_disjoint_or {P Q : Fin n → Fin n → Bool}
    (hdisj : ∀ u v, ¬(P u v = true ∧ Q u v = true)) :
    countPairs (fun u v => P u v || Q u v) = countPairs P + countPairs Q := by
  unfold countPairs
  rw [← sumFinNat_add]
  apply sumFinNat_congr; intro u
  exact countFin_disjoint_or (fun v => hdisj u v)

theorem countPairs_le {P Q : Fin n → Fin n → Bool}
    (hle : ∀ u v, P u v = true → Q u v = true) :
    countPairs P ≤ countPairs Q := by
  unfold countPairs
  apply sumFinNat_le; intro u
  exact countFin_le (fun v hv => hle u v hv)

/-- If `P` holds on `(a, b)`, then `countPairs P ≥ 1`, and subtracting `(a, b)` reduces by 1. -/
theorem countPairs_remove_one {P : Fin n → Fin n → Bool} {a b : Fin n} (hab : P a b = true) :
    countPairs P = countPairs (fun u v => P u v && decide (¬(u = a ∧ v = b))) + 1 := by
  have h1 : countPairs (fun u v => decide (u = a ∧ v = b)) = 1 := by
    unfold countPairs
    simp only [countFin_eq_sumFinNat]
    have hinner : ∀ u : Fin n,
        sumFinNat n (fun v => if decide (u = a ∧ v = b) then 1 else 0) = if u = a then 1 else 0 := by
      intro u
      by_cases hu : u = a
      · subst hu
        rw [sumFinNat_congr (g := fun v => if v = b then 1 else 0)]
        · simp [sumFinNat_ite_eq b 1]
        · intro v; by_cases hv : v = b <;> simp [hv]
      · simp [hu]
        rw [sumFinNat_congr (g := fun _ => 0)]
        · exact sumFinNat_zero n
        · intro v; simp
    rw [sumFinNat_congr hinner]
    exact sumFinNat_ite_eq a 1
  have hsplit : ∀ u v, P u v =
      ((P u v && decide (¬(u = a ∧ v = b))) || decide (u = a ∧ v = b)) := by
    intro u v
    by_cases h : u = a ∧ v = b
    · obtain ⟨rfl, rfl⟩ := h; simp [hab]
    · simp [h]
  rw [countPairs_congr hsplit, countPairs_disjoint_or, h1]
  intro u v ⟨h1, h2⟩
  simp at h1 h2
  rcases h1.2 with h | h
  · exact h h2.1
  · exact h h2.2

theorem countPairs_eq_zero_iff {P : Fin n → Fin n → Bool} :
    countPairs P = 0 ↔ ∀ u v, P u v = false := by
  unfold countPairs
  constructor
  · intro h u v
    have h1 := sumFinNat_le (n := n)
      (f := fun u' => if u' = u then countFin n (fun v' => P u v') else 0)
      (g := fun u' => countFin n (fun v' => P u' v'))
      (fun u' => by
        by_cases h' : u' = u
        · subst h'; simp
        · simp [h'])
    have h2 := sumFinNat_ite_eq (n := n) u (countFin n (fun v' => P u v'))
    rw [h2] at h1
    have hu0 : countFin n (fun v' => P u v') = 0 := by omega
    exact (countFin_eq_zero_iff.mp hu0) v
  · intro h
    rw [sumFinNat_congr (g := fun _ => 0)]
    · exact sumFinNat_zero n
    · intro u; exact countFin_eq_zero_iff.mpr (h u)

theorem countPairs_pos_of_exists {P : Fin n → Fin n → Bool} (h : ∃ u v, P u v = true) :
    0 < countPairs P := by
  obtain ⟨u, v, huv⟩ := h
  rw [countPairs_remove_one huv]
  omega

/-- Exact decomposition when `countPairs P = 1`. -/
theorem countPairs_eq_one_elim {P : Fin n → Fin n → Bool} (h : countPairs P = 1) :
    ∃ a b, P a b = true ∧ ∀ u v, P u v = true → u = a ∧ v = b := by
  have hex : ∃ a b, P a b = true := Classical.byContradiction fun hno => by
    have hall : ∀ u v, P u v = false := by
      intro u v
      cases hp : P u v
      · rfl
      · exfalso; exact hno ⟨u, v, hp⟩
    have := countPairs_eq_zero_iff.mpr hall
    omega
  obtain ⟨a, b, hab⟩ := hex
  have hrem := countPairs_remove_one hab
  have h0 : countPairs (fun u v => P u v && decide (¬(u = a ∧ v = b))) = 0 := by omega
  have hall0 := countPairs_eq_zero_iff.mp h0
  refine ⟨a, b, hab, fun u v huv => ?_⟩
  have := hall0 u v
  simp [huv] at this
  exact this

/-- Exact decomposition when `countPairs P = 2`. -/
theorem countPairs_eq_two_elim {P : Fin n → Fin n → Bool} (h : countPairs P = 2) :
    ∃ a₁ b₁ a₂ b₂, ¬(a₁ = a₂ ∧ b₁ = b₂) ∧ P a₁ b₁ = true ∧ P a₂ b₂ = true ∧
      ∀ u v, P u v = true → (u = a₁ ∧ v = b₁) ∨ (u = a₂ ∧ v = b₂) := by
  have hex1 : ∃ a₁ b₁, P a₁ b₁ = true := Classical.byContradiction fun hno => by
    have hall : ∀ u v, P u v = false := by
      intro u v; cases hp : P u v; rfl; exfalso; exact hno ⟨u, v, hp⟩
    have := countPairs_eq_zero_iff.mpr hall; omega
  obtain ⟨a₁, b₁, hab1⟩ := hex1
  have hrem := countPairs_remove_one hab1
  have h1 : countPairs (fun u v => P u v && decide (¬(u = a₁ ∧ v = b₁))) = 1 := by omega
  obtain ⟨a₂, b₂, hab2, huniq2⟩ := countPairs_eq_one_elim h1
  simp at hab2
  refine ⟨a₁, b₁, a₂, b₂, fun ⟨he1, he2⟩ => ?_, hab1, hab2.1, fun u v huv => ?_⟩
  · rcases hab2.2 with h | h
    · exact h he1.symm
    · exact h he2.symm
  · by_cases heq : u = a₁ ∧ v = b₁
    · exact Or.inl heq
    · exact Or.inr (huniq2 u v (by simp [huv, heq]))

/-- Undirected reachability within a vertex subset `Sub : Fin n → Bool`. -/
inductive ReachIn (Sub : Fin n → Bool) : Fin n → Fin n → Prop where
  | refl (u : Fin n) (hu : Sub u = true) : ReachIn Sub u u
  | step {u v w : Fin n} (huv : ReachIn Sub u v) (hw : Sub w = true) (he : 0 < G.w v w) :
      ReachIn Sub u w

theorem ReachIn_left {Sub : Fin n → Bool} {u v : Fin n} (h : G.ReachIn Sub u v) : Sub u = true := by
  induction h with
  | refl hu => exact hu
  | step _ _ _ ih => exact ih

theorem ReachIn_right {Sub : Fin n → Bool} {u v : Fin n} (h : G.ReachIn Sub u v) : Sub v = true := by
  induction h with
  | refl hu => exact hu
  | step _ hw _ _ => exact hw

theorem ReachIn_trans {Sub : Fin n → Bool} {u v w : Fin n}
    (h1 : G.ReachIn Sub u v) (h2 : G.ReachIn Sub v w) : G.ReachIn Sub u w := by
  induction h2 with
  | refl _ => exact h1
  | step _ hw he ih => exact ReachIn.step ih hw he

theorem ReachIn_symm {Sub : Fin n → Bool} {u v : Fin n}
    (h : G.ReachIn Sub u v) : G.ReachIn Sub v u := by
  induction h with
  | refl hu => exact ReachIn.refl _ hu
  | @step v0 w0 huv hw he ih =>
    have hv := G.ReachIn_right huv
    have he' : 0 < G.w w0 v0 := by rw [G.w_sym]; exact he
    exact G.ReachIn_trans (ReachIn.step (ReachIn.refl w0 hw) hv he') ih

/-- Every connected non-empty subset `C` satisfies `2|E(C)| + 2 ≥ 2|C|` (spanning tree bound!). -/
theorem connected_ordered_edges_ge (C : Fin n → Bool)
    (hconn : ∀ u v, C u = true → C v = true → G.ReachIn C u v)
    (hne : ∃ r, C r = true) :
    2 * countFin n C ≤ countPairs (fun u v => C u && C v && G.hasEdge u v) + 2 := by
  -- Prove by induction on `k := countFin n C - countFin n A` that for any `A ⊆ C` with `1 ≤ |A|`
  -- and `2|A| ≤ countPairs(A) + 2`, we can grow `A` one vertex at a time until `A = C`!
  suffices hgrow : ∀ (k : Nat) (A : Fin n → Bool),
      (∀ u, A u = true → C u = true) →
      (∃ r, A r = true) →
      countFin n C - countFin n A = k →
      2 * countFin n A ≤ countPairs (fun u v => A u && A v && G.hasEdge u v) + 2 →
      2 * countFin n C ≤ countPairs (fun u v => C u && C v && G.hasEdge u v) + 2 by
    obtain ⟨r, hr⟩ := hne
    let A0 : Fin n → Bool := fun u => decide (u = r)
    have hA0_card : countFin n A0 = 1 := by
      rw [countFin_eq_sumFinNat]
      have := sumFinNat_ite_eq (n := n) r 1
      simpa [A0] using this
    refine hgrow (countFin n C - countFin n A0) A0
      (fun u hu => by simp [A0] at hu; subst hu; exact hr)
      ⟨r, by simp [A0]⟩ rfl (by omega)
  intro k
  induction k with
  | zero =>
    intro A hAC _ hdiff hinv
    have hle := countFin_le hAC
    have heq_card : countFin n A = countFin n C := by omega
    have hCA : ∀ u, C u = true → A u = true := by
      intro u hcu
      cases hau : A u
      · exfalso
        have hlt := countFin_lt hAC ⟨u, hau, hcu⟩
        omega
      · rfl
    have hpeq : countPairs (fun u v => A u && A v && G.hasEdge u v) =
                countPairs (fun u v => C u && C v && G.hasEdge u v) := by
      apply countPairs_congr; intro u v
      have hu : A u = C u := by cases h : A u <;> cases h' : C u <;> first | rfl | (exfalso; have := hAC u h; simp_all) | (exfalso; have := hCA u h'; simp_all)
      have hv : A v = C v := by cases h : A v <;> cases h' : C v <;> first | rfl | (exfalso; have := hAC v h; simp_all) | (exfalso; have := hCA v h'; simp_all)
      rw [hu, hv]
    omega
  | succ k ih =>
    intro A hAC ⟨r, hr⟩ hdiff hinv
    -- Since `countFin n A < countFin n C`, there exists `t ∈ C \ A`.
    have hex_out : ∃ t, C t = true ∧ A t = false := Classical.byContradiction fun hno => by
      have hCA : ∀ u, C u = true → A u = true := by
        intro u hcu; cases hau : A u; exfalso; exact hno ⟨u, hcu, hau⟩; rfl
      have hle1 := countFin_le hAC
      have hle2 := countFin_le hCA
      omega
    obtain ⟨t, hct, hat⟩ := hex_out
    -- Walk along the path from `r ∈ A` to `t ∈ C \ A` to find an edge `(u, v)` with `u ∈ A, v ∈ C \ A`!
    have hpath := hconn r t (hAC r hr) hct
    have hex_edge : ∃ u v, A u = true ∧ C v = true ∧ A v = false ∧ 0 < G.w u v := by
      clear hdiff hinv ih hct
      induction hpath with
      | refl _ => simp [hr] at hat
      | step hrv hcw he ih_p =>
        cases hav : A _
        · exact ih_p hav
        · exact ⟨_, _, hav, hcw, hat, he⟩
    obtain ⟨u0, v0, hau0, hcv0, hav0, he0⟩ := hex_edge
    let A' : Fin n → Bool := fun x => A x || decide (x = v0)
    have hA'C : ∀ x, A' x = true → C x = true := by
      intro x hx; simp [A'] at hx
      rcases hx with hx | rfl; exact hAC x hx; exact hcv0
    have hcard_A' : countFin n A' = countFin n A + 1 := by
      rw [countFin_disjoint_or]
      · rw [countFin_eq_sumFinNat (fun x => decide (x = v0))]
        have := sumFinNat_ite_eq (n := n) v0 1
        simpa using this
      · intro x ⟨h1, h2⟩; simp at h2; subst h2; simp [hav0] at h1
    -- Both `(u0, v0)` and `(v0, u0)` are new edges in `A'` not in `A`!
    have hne_uv : u0 ≠ v0 := fun heq => by subst heq; simp [hav0] at hau0
    let P_A := fun x y => A x && A y && G.hasEdge x y
    let P_A' := fun x y => A' x && A' y && G.hasEdge x y
    have h_uv : P_A' u0 v0 = true := by simp [P_A', A', hau0, WeightedGraph.hasEdge, he0]
    have h_vu : P_A' v0 u0 = true := by
      simp [P_A', A', hau0, WeightedGraph.hasEdge, G.w_sym v0 u0, he0]
    have hstep1 := countPairs_remove_one (P := P_A') h_uv
    let Q1 := fun x y => P_A' x y && decide (¬(x = u0 ∧ y = v0))
    change countPairs P_A' = countPairs Q1 + 1 at hstep1
    have h_vu1 : Q1 v0 u0 = true := by
      simp [Q1, h_vu, hne_uv.symm]
    have hstep2 := countPairs_remove_one (P := Q1) h_vu1
    have hA_le_Q2 : countPairs P_A ≤ countPairs (fun x y => Q1 x y && decide (¬(x = v0 ∧ y = u0))) := by
      apply countPairs_le
      intro x y hxy
      simp [P_A] at hxy
      have hne1 : ¬(x = u0 ∧ y = v0) := fun ⟨_, hy⟩ => by subst hy; simp [hav0] at hxy
      have hne2 : ¬(x = v0 ∧ y = u0) := fun ⟨hx, _⟩ => by subst hx; simp [hav0] at hxy
      have hor1 : x ≠ u0 ∨ y ≠ v0 := by
        by_cases hx : x = u0
        · exact Or.inr (fun hy => hne1 ⟨hx, hy⟩)
        · exact Or.inl hx
      have hor2 : x ≠ v0 ∨ y ≠ u0 := by
        by_cases hx : x = v0
        · exact Or.inr (fun hy => hne2 ⟨hx, hy⟩)
        · exact Or.inl hx
      simp [Q1, P_A', A', hxy, hor1, hor2]
    have hinv' : 2 * countFin n A' ≤ countPairs P_A' + 2 := by
      change 2 * countFin n A ≤ countPairs P_A + 2 at hinv
      omega
    exact ih A' hA'C ⟨r, by simp [A', hr]⟩ (by omega) hinv'

/-- The directed preorder `u ⪰ v` with respect to `(colA, colB)`:
    every minimum `AK`-cut containing `v` also contains `u`. -/
def preord (colA colB : Fin c) (u v : Fin n) : Prop :=
  ∀ (S : Fin c → Bool) (Y : Fin n → Bool),
    S colA = true → S colB = false → G.IsMinCut S Y → Y v = true → Y u = true

/-- Directed reachability in `D(W)` from `u` to `v`. -/
inductive DirReach (colA colB : Fin c) (W : Fin n → Bool) : Fin n → Fin n → Prop where
  | refl (u : Fin n) (hu : W u = true) : DirReach colA colB W u u
  | step {u v w : Fin n} (huv : DirReach colA colB W u v) (hw : W w = true)
      (he : 0 < G.w v w) (hp : G.preord colA colB v w) :
      DirReach colA colB W u w

/-- The `AB`-region indicator on colors `Fin c`. -/
def regAB (colA colB : Fin c) : Fin c → Bool :=
  fun k => decide (k = colA ∨ k = colB)

/-- Helper: `edgeSum` restricted to a subset `A` against a 1-edge or 2-edge cut! -/
theorem edgeSum_le_of_pointwise {A₁ B₁ A₂ B₂ : Fin n → Bool}
    (h : ∀ u v, A₁ u = true → B₁ v = true → 0 < G.w u v → A₂ u = true ∧ B₂ v = true) :
    G.edgeSum A₁ B₁ ≤ G.edgeSum A₂ B₂ := by
  unfold edgeSum
  apply sumFin_le; intro u
  apply sumFin_le; intro v
  have hw := G.w_nonneg u v
  cases ha1 : A₁ u <;> cases hb1 : B₁ v <;> simp
  · cases A₂ u <;> cases B₂ v <;> simp [hw]
  · cases A₂ u <;> cases B₂ v <;> simp [hw]
  · cases A₂ u <;> cases B₂ v <;> simp [hw]
  · by_cases hpos : 0 < G.w u v
    · obtain ⟨ha2, hb2⟩ := h u v ha1 hb1 hpos
      simp [ha2, hb2]
    · have hw0 : G.w u v = 0 := by omega
      cases A₂ u <;> cases B₂ v <;> simp [hw0]

/-- Single-edge exact sum: `sumFin n (fun u => sumFin n (fun v => if u = a ∧ v = b then w u v else 0)) = w a b`. -/
theorem edgeSum_single (a b : Fin n) :
    G.edgeSum (fun u => decide (u = a)) (fun v => decide (v = b)) = G.w a b := by
  unfold edgeSum
  have hinner : ∀ u : Fin n,
      sumFin n (fun v => if decide (u = a) && decide (v = b) then G.w u v else 0) =
      if u = a then G.w a b else 0 := by
    intro u
    by_cases hu : u = a
    · subst hu
      rw [sumFin_congr (g := fun v => if v = b then G.w u b else 0)]
      · simp [sumFin_ite_eq b (G.w u b)]
      · intro v; by_cases hv : v = b <;> simp [hv]
    · simp [hu]
      rw [sumFin_congr (g := fun _ => 0)]
      · exact sumFin_zero n
      · intro v; simp
  rw [sumFin_congr hinner]
  exact sumFin_ite_eq a (G.w a b)

/-- Helper: if every positive edge in `(A, B)` is either in `(A, B')` or equals `(a, b)`,
    then `edgeSum A B ≤ edgeSum A B' + w a b`. -/
theorem edgeSum_le_add_single {A B B' : Fin n → Bool} {a b : Fin n}
    (h : ∀ u v, A u = true → B v = true → 0 < G.w u v → B' v = true ∨ (u = a ∧ v = b)) :
    G.edgeSum A B ≤ G.edgeSum A B' + G.w a b := by
  rw [← G.edgeSum_single a b]
  unfold edgeSum
  rw [← sumFin_add]
  apply sumFin_le; intro u
  rw [← sumFin_add]
  apply sumFin_le; intro v
  have hw := G.w_nonneg u v
  have hwab := G.w_nonneg a b
  have hwav := G.w_nonneg a v
  have hwub := G.w_nonneg u b
  by_cases hpos : 0 < G.w u v
  · cases ha : A u
    · simp; by_cases h1 : u = a <;> by_cases h2 : v = b <;> simp [h1, h2] <;> omega
    · cases hb : B v
      · simp; cases B' v <;> (by_cases h1 : u = a <;> by_cases h2 : v = b <;> simp [h1, h2] <;> omega)
      · rcases h u v ha hb hpos with hb' | ⟨rfl, rfl⟩
        · simp [hb']; by_cases h1 : u = a <;> by_cases h2 : v = b <;> simp [h1, h2] <;> omega
        · simp; cases B' v <;> simp <;> omega
  · have hw0 : G.w u v = 0 := by omega
    simp [hw0]

/-- LEMMA B (No Degree-1 Component): Suppose `C` is a subset of `W ⊆ X` separated from `W \ C`
    by AT MOST ONE edge (in fact exactly 1 edge `(v₁, u₁)` with `v₁ ∈ C, u₁ ∈ W \ C`).
    - If `C ⊆ S` (contains no `A`-boundary vertex) and `(u₁, v₁)` is broken (`u₁ ∉ Y, v₁ ∈ Y`), contradiction!
    - If `C ⊆ R` (contains no `B`-boundary vertex) and `(v₁, u₁)` is broken (`v₁ ∉ Y, u₁ ∈ Y`), contradiction! -/
theorem no_deg1_S_component {colA colB : Fin c} {X W C Y : Fin n → Bool} {reg : Fin c → Bool}
    (hX : G.IsMinimalMinCut (regAB colA colB) X)
    (hWX : ∀ u, W u = true → X u = true)
    (hW_iso : ∀ u v, W u = true → X v = true → W v = false → G.w u v = 0)
    (hCW : ∀ u, C u = true → W u = true)
    (hC_noA : ∀ u, C u = true → G.bdy u ≠ some colA)
    (hregA : reg colA = true) (hregB : reg colB = false)
    (hY : G.IsMinCut reg Y)
    {v₁ u₁ : Fin n} (hv1 : C v₁ = true) (hu1_in : W u₁ = true) (hu1_out : C u₁ = false)
    (hY_v1 : Y v₁ = true) (hY_u1 : Y u₁ = false)
    (huniq : ∀ v u, C v = true → W u = true → C u = false → 0 < G.w v u → v = v₁ ∧ u = u₁) :
    False := by
  let U : Fin n → Bool := fun u => C u && Y u
  have hU_ne : ∃ u, U u = true := ⟨v₁, by simp [U, hv1, hY_v1]⟩
  have hUX : ∀ u, U u = true → X u = true := fun u hu => by
    simp [U] at hu; exact hWX u (hCW u hu.1)
  have hUbdy : ∀ u, U u = true → G.bdy u = none := by
    intro u hu
    simp [U] at hu
    cases hbu : G.bdy u with
    | none => rfl
    | some k =>
      exfalso
      have hxk := hX.1.1 u k hbu
      have hxu := hWX u (hCW u hu.1)
      simp [regAB, hxu] at hxk
      rcases hxk with rfl | rfl
      · exact hC_noA u hu.1 hbu
      · have hyk := hY.1 u k hbu
        simp [hregB, hu.2] at hyk
  -- Every edge from `U` to `X \ U` crosses `Y` (its other endpoint has `Y = false`)!
  have h_all_cross : ∀ u v, U u = true → X v = true → U v = false → 0 < G.w u v → Y v = false := by
    intro u v hu hxv huv hpos
    simp [U] at hu huv
    by_cases hwv : W v = true
    · by_cases hcv : C v = true
      · exact huv hcv
      · have hcvf : C v = false := by cases h : C v <;> simp_all
        obtain ⟨_, rfl⟩ := huniq u v hu.1 hwv hcvf hpos
        exact hY_u1
    · have hwvf : W v = false := by cases h : W v <;> simp_all
      have := hW_iso u v (hCW u hu.1) hxv hwvf
      omega
  -- Remove `U` from `Y`: `Y' = Y \ U` is still `reg`-homologous and strictly cheaper!
  let Y' : Fin n → Bool := fun u => Y u && !U u
  have hhom : G.Homologous reg Y' := by
    intro u k hbu
    have huf : U u = false := by cases h : U u; rfl; have := hUbdy u h; simp_all
    simp [Y', huf, hY.1 u k hbu]
  have hopt := hY.2 Y' hhom
  have hdiff := G.cutWeight_diff Y U (fun u hu => by simp [U] at hu; exact hu.2)
  change G.cutWeight Y' - G.cutWeight Y = G.edgeSum U (fun v => Y v && !U v) - G.edgeSum U (fun v => !Y v) at hdiff
  -- Bound: `edgeSum U (Y && !U) ≤ edgeSum U (!X)` (since no edge from `U` to `X \ U` has `Y = true`!)
  have h1 : G.edgeSum U (fun v => Y v && !U v) ≤ G.edgeSum U (fun v => !X v) := by
    apply G.edgeSum_le_of_pointwise
    intro u v hu hyv hpos
    simp at hyv
    refine ⟨hu, ?_⟩
    cases hxv : X v
    · rfl
    · have := h_all_cross u v hu hxv hyv.2 hpos
      simp [hyv.1] at this
  -- Bound: `edgeSum U (X && !U) ≤ edgeSum U (!Y)` (every edge from `U` to `X \ U` has `!Y = true`!)
  have h2 : G.edgeSum U (fun v => X v && !U v) ≤ G.edgeSum U (fun v => !Y v) := by
    apply G.edgeSum_le_of_pointwise
    intro u v hu hxv hpos
    simp at hxv
    exact ⟨hu, by simp [h_all_cross u v hu hxv.1 hxv.2 hpos]⟩
  have hstrict := G.minimalMinCut_strict_interior hX hUX hUbdy hU_ne
  omega

/-- Symmetric LEMMA B for an `R`-component `C ⊆ R` with `|∂_W(C, W \ C)| = 1`! -/
theorem no_deg1_R_component {colA colB : Fin c} {X W C Y : Fin n → Bool} {reg : Fin c → Bool}
    (hX : G.IsMinimalMinCut (regAB colA colB) X)
    (hWX : ∀ u, W u = true → X u = true)
    (hW_iso : ∀ u v, W u = true → X v = true → W v = false → G.w u v = 0)
    (hCW : ∀ u, C u = true → W u = true)
    (hC_noB : ∀ u, C u = true → G.bdy u ≠ some colB)
    (hregA : reg colA = true) (hregB : reg colB = false)
    (hY : G.IsMinCut reg Y)
    {u₁ v₁ : Fin n} (hu1 : C u₁ = true) (hv1_in : W v₁ = true) (hv1_out : C v₁ = false)
    (hY_u1 : Y u₁ = false) (hY_v1 : Y v₁ = true)
    (huniq : ∀ u v, C u = true → W v = true → C v = false → 0 < G.w u v → u = u₁ ∧ v = v₁) :
    False := by
  let Z : Fin n → Bool := fun u => C u && !Y u
  have hZ_ne : ∃ u, Z u = true := ⟨u₁, by simp [Z, hu1, hY_u1]⟩
  have hZX : ∀ u, Z u = true → X u = true := fun u hu => by
    simp [Z] at hu; exact hWX u (hCW u hu.1)
  have hZbdy : ∀ u, Z u = true → G.bdy u = none := by
    intro u hu
    simp [Z] at hu
    cases hbu : G.bdy u with
    | none => rfl
    | some k =>
      exfalso
      have hxk := hX.1.1 u k hbu
      have hxu := hWX u (hCW u hu.1)
      simp [regAB, hxu] at hxk
      rcases hxk with rfl | rfl
      · have hyk := hY.1 u k hbu
        simp [hregA, hu.2] at hyk
      · exact hC_noB u hu.1 hbu
  -- Every edge from `Z` to `X \ Z` has its other endpoint in `Y`!
  have h_all_inY : ∀ u v, Z u = true → X v = true → Z v = false → 0 < G.w u v → Y v = true := by
    intro u v hu hxv hzv hpos
    simp [Z] at hu hzv
    by_cases hwv : W v = true
    · by_cases hcv : C v = true
      · exact hzv hcv
      · have hcvf : C v = false := by cases h : C v <;> simp_all
        obtain ⟨_, rfl⟩ := huniq u v hu.1 hwv hcvf hpos
        exact hY_v1
    · have hwvf : W v = false := by cases h : W v <;> simp_all
      have := hW_iso u v (hCW u hu.1) hxv hwvf
      omega
  let Y' : Fin n → Bool := fun u => Y u || Z u
  have hhom : G.Homologous reg Y' := by
    intro u k hbu
    have hzf : Z u = false := by cases h : Z u; rfl; have := hZbdy u h; simp_all
    simp [Y', hzf, hY.1 u k hbu]
  have hopt := hY.2 Y' hhom
  have hdiff := G.cutWeight_union Y Z (fun u hu => by simp [Z] at hu; exact hu.2)
  change G.cutWeight Y' - G.cutWeight Y = G.edgeSum Z (fun v => !(Y v || Z v)) - G.edgeSum Z Y at hdiff
  have h1 : G.edgeSum Z (fun v => !(Y v || Z v)) ≤ G.edgeSum Z (fun v => !X v) := by
    apply G.edgeSum_le_of_pointwise
    intro u v hu hyv hpos
    simp at hyv
    refine ⟨hu, ?_⟩
    cases hxv : X v
    · rfl
    · have := h_all_inY u v hu hxv hyv.2 hpos
      simp [hyv.1] at this
  have h2 : G.edgeSum Z (fun v => X v && !Z v) ≤ G.edgeSum Z Y := by
    apply G.edgeSum_le_of_pointwise
    intro u v hu hxv hpos
    simp at hxv
    exact ⟨hu, h_all_inY u v hu hxv.1 hxv.2 hpos⟩
  have hstrict := G.minimalMinCut_strict_interior hX hZX hZbdy hZ_ne
  omega

/-- LEMMA C (Degree-2 Component Supermodular Extraction — `S`-side):
    If `C ⊆ S` has EXACTLY 2 boundary edges `(v₁, u₁)` and `(v₂, u₂)` to `W \ C`,
    and BOTH are broken by minimum `AK`-cuts `Y₁, Y₂`, then there exists a non-empty
    boundary-free subset `T ⊆ C` containing BOTH `v₁` and `v₂` such that
    `W(T, C \ T) ≤ W(T, V \ X)`! -/
theorem deg2_S_component_supermodular {colA colB : Fin c} {X W C Y₁ Y₂ : Fin n → Bool}
    {reg₁ reg₂ : Fin c → Bool}
    (hX : G.IsMinimalMinCut (regAB colA colB) X)
    (hWX : ∀ u, W u = true → X u = true)
    (hW_iso : ∀ u v, W u = true → X v = true → W v = false → G.w u v = 0)
    (hCW : ∀ u, C u = true → W u = true)
    (hC_noA : ∀ u, C u = true → G.bdy u ≠ some colA)
    (hreg1A : reg₁ colA = true) (hreg1B : reg₁ colB = false) (hY1 : G.IsMinCut reg₁ Y₁)
    (hreg2A : reg₂ colA = true) (hreg2B : reg₂ colB = false) (hY2 : G.IsMinCut reg₂ Y₂)
    {v₁ u₁ v₂ u₂ : Fin n} (hne_e : ¬(v₁ = v₂ ∧ u₁ = u₂))
    (hv1 : C v₁ = true) (hu1_in : W u₁ = true) (hu1_out : C u₁ = false) (hw1 : 0 < G.w v₁ u₁)
    (hv2 : C v₂ = true) (hu2_in : W u₂ = true) (hu2_out : C u₂ = false) (hw2 : 0 < G.w v₂ u₂)
    (hY1_v1 : Y₁ v₁ = true) (hY1_u1 : Y₁ u₁ = false)
    (hY2_v2 : Y₂ v₂ = true) (hY2_u2 : Y₂ u₂ = false)
    (huniq : ∀ v u, C v = true → W u = true → C u = false → 0 < G.w v u →
      (v = v₁ ∧ u = u₁) ∨ (v = v₂ ∧ u = u₂)) :
    ∃ T : Fin n → Bool,
      (∀ u, T u = true → C u = true) ∧
      (∀ u, T u = true → G.bdy u = none) ∧
      T v₁ = true ∧ T v₂ = true ∧
      G.edgeSum T (fun v => C v && !T v) ≤ G.edgeSum T (fun v => !X v) := by
  -- Helper proving one-sided bound on `U = C ∩ Y` for a broken edge `(va, ua)` with other edge `(vb, ub)`!
  have hone : ∀ (Y : Fin n → Bool) (reg : Fin c → Bool),
      reg colA = true → reg colB = false → G.IsMinCut reg Y →
      ∀ (va ua vb ub : Fin n), ¬(va = vb ∧ ua = ub) →
        C va = true → W ua = true → C ua = false → 0 < G.w va ua →
        C vb = true → W ub = true → C ub = false → 0 < G.w vb ub →
        Y va = true → Y ua = false →
        (∀ v u, C v = true → W u = true → C u = false → 0 < G.w v u →
          (v = va ∧ u = ua) ∨ (v = vb ∧ u = ub)) →
        let U := fun u => C u && Y u
        U va = true ∧ U vb = true ∧
        (∀ u, U u = true → G.bdy u = none) ∧
        G.w va ua - G.w vb ub ≤ G.edgeSum U (fun v => !X v) - G.edgeSum U (fun v => C v && !U v) := by
    intro Y reg hrA hrB hY va ua vb ub hne hva hua_in hua_out hwa hvb hub_in hub_out hwb hYva hYua hun U
    have hUva : U va = true := by simp [U, hva, hYva]
    have hUX : ∀ u, U u = true → X u = true := fun u hu => by simp [U] at hu; exact hWX u (hCW u hu.1)
    have hUbdy : ∀ u, U u = true → G.bdy u = none := by
      intro u hu; simp [U] at hu
      cases hbu : G.bdy u with
      | none => rfl
      | some k =>
        exfalso
        have hxk := hX.1.1 u k hbu; have hxu := hWX u (hCW u hu.1)
        simp [regAB, hxu] at hxk
        rcases hxk with rfl | rfl
        · exact hC_noA u hu.1 hbu
        · have hyk := hY.1 u k hbu; simp [hrB, hu.2] at hyk
    -- First prove `Y vb = true ∧ Y ub = true` (otherwise `U` has ZERO edges to `(X \ U) ∩ Y`, contradicting minimality!)
    have hY_vb_ub : Y vb = true ∧ Y ub = true := Classical.byContradiction fun hnot => by
      have h_all_cross : ∀ u v, U u = true → X v = true → U v = false → 0 < G.w u v → Y v = false := by
        intro u v hu hxv huv hpos
        simp [U] at hu huv
        by_cases hwv : W v = true
        · by_cases hcv : C v = true
          · exact huv hcv
          · have hcvf : C v = false := by cases h : C v <;> simp_all
            rcases hun u v hu.1 hwv hcvf hpos with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · exact hYua
            · cases hyub : Y v
              · rfl
              · exfalso; exact hnot ⟨hu.2, hyub⟩
        · have hwvf : W v = false := by cases h : W v <;> simp_all
          have := hW_iso u v (hCW u hu.1) hxv hwvf; omega
      let Y' : Fin n → Bool := fun u => Y u && !U u
      have hhom : G.Homologous reg Y' := by
        intro u k hbu
        have huf : U u = false := by cases h : U u; rfl; have := hUbdy u h; simp_all
        simp [Y', huf, hY.1 u k hbu]
      have hopt := hY.2 Y' hhom
      have hdiff := G.cutWeight_diff Y U (fun u hu => by simp [U] at hu; exact hu.2)
      change G.cutWeight Y' - G.cutWeight Y = G.edgeSum U (fun v => Y v && !U v) - G.edgeSum U (fun v => !Y v) at hdiff
      have h1 : G.edgeSum U (fun v => Y v && !U v) ≤ G.edgeSum U (fun v => !X v) := by
        apply G.edgeSum_le_of_pointwise
        intro u v hu hyv hpos; simp at hyv; refine ⟨hu, ?_⟩
        cases hxv : X v; rfl
        have := h_all_cross u v hu hxv hyv.2 hpos; simp [hyv.1] at this
      have h2 : G.edgeSum U (fun v => X v && !U v) ≤ G.edgeSum U (fun v => !Y v) := by
        apply G.edgeSum_le_of_pointwise
        intro u v hu hxv hpos; simp at hxv
        exact ⟨hu, by simp [h_all_cross u v hu hxv.1 hxv.2 hpos]⟩
      have hstrict := G.minimalMinCut_strict_interior hX hUX hUbdy ⟨va, hUva⟩
      omega
    have hUvb : U vb = true := by simp [U, hvb, hY_vb_ub.1]
    -- Now compute the exact bound from `cutWeight (Y \ U) ≥ cutWeight Y`!
    let Y' : Fin n → Bool := fun u => Y u && !U u
    have hhom : G.Homologous reg Y' := by
      intro u k hbu
      have huf : U u = false := by cases h : U u; rfl; have := hUbdy u h; simp_all
      simp [Y', huf, hY.1 u k hbu]
    have hopt := hY.2 Y' hhom
    have hdiff := G.cutWeight_diff Y U (fun u hu => by simp [U] at hu; exact hu.2)
    change G.cutWeight Y' - G.cutWeight Y = G.edgeSum U (fun v => Y v && !U v) - G.edgeSum U (fun v => !Y v) at hdiff
    -- Bound 1: `edgeSum U (Y && !U) ≤ edgeSum U (!X) + w vb ub`!
    have h1 : G.edgeSum U (fun v => Y v && !U v) ≤ G.edgeSum U (fun v => !X v) + G.w vb ub := by
      apply G.edgeSum_le_add_single
      intro u v hu hyv hpos
      simp at hyv
      cases hxv : X v
      · exact Or.inl (by simp)
      · right
        have huC : C u = true := by simp [U] at hu; exact hu.1
        have hwv : W v = true := by
          cases hwv' : W v
          · exfalso; have := hW_iso u v (hCW u huC) hxv hwv'; omega
          · rfl
        have hcvf : C v = false := by
          cases hcv' : C v; rfl
          simp [U, hcv', hyv.1] at hyv
        rcases hun u v huC hwv hcvf hpos with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exfalso; simp [hYua] at hyv
        · exact ⟨rfl, rfl⟩
    -- Bound 2: `edgeSum U (C && !U) + w va ua ≤ edgeSum U (!Y)`!
    have h2 : G.edgeSum U (fun v => C v && !U v) + G.w va ua ≤ G.edgeSum U (fun v => !Y v) := by
      rw [← G.edgeSum_single va ua]
      unfold edgeSum
      rw [← sumFin_add]
      apply sumFin_le; intro u
      rw [← sumFin_add]
      apply sumFin_le; intro v
      have hw := G.w_nonneg u v
      by_cases heq : u = va ∧ v = ua
      · obtain ⟨rfl, rfl⟩ := heq
        simp [hUva, hua_out, hYua]
      · have hdec : (decide (u = va) && decide (v = ua)) = false := by
          by_cases h1 : u = va <;> by_cases h2 : v = ua <;> simp_all
        simp [hdec]
        cases hu : U u
        · simp
        · cases hcv : C v
          · cases hyv : Y v <;> simp [hw]
          · cases huv : U v
            · have hyv : Y v = false := by simp [U, hcv] at huv; exact huv
              simp [hyv]
            · cases hyv : Y v <;> simp [hw]
    exact ⟨hUva, hUvb, hUbdy, by omega⟩
  -- Apply `hone` to BOTH `(v₁, u₁)` with `Y₁` AND `(v₂, u₂)` with `Y₂`!
  have hb1 := hone Y₁ reg₁ hreg1A hreg1B hY1 v₁ u₁ v₂ u₂ hne_e hv1 hu1_in hu1_out hw1 hv2 hu2_in hu2_out hw2 hY1_v1 hY1_u1 huniq
  have hb2 := hone Y₂ reg₂ hreg2A hreg2B hY2 v₂ u₂ v₁ u₁ (fun ⟨h1, h2⟩ => hne_e ⟨h1.symm, h2.symm⟩)
    hv2 hu2_in hu2_out hw2 hv1 hu1_in hu1_out hw1 hY2_v2 hY2_u2
    (fun v u h1 h2 h3 h4 => (huniq v u h1 h2 h3 h4).symm)
  let U₁ : Fin n → Bool := fun u => C u && Y₁ u
  let U₂ : Fin n → Bool := fun u => C u && Y₂ u
  have hsup := G.supermodular_interior C (fun v => !X v) U₁ U₂
    (fun u hu => by simp [U₁] at hu; exact hu.1)
    (fun u hu => by simp [U₂] at hu; exact hu.1)
  have h1 : G.w v₁ u₁ - G.w v₂ u₂ ≤ G.edgeSum U₁ (fun v => !X v) - G.edgeSum U₁ (fun v => C v && !U₁ v) := hb1.2.2.2
  have h2 : G.w v₂ u₂ - G.w v₁ u₁ ≤ G.edgeSum U₂ (fun v => !X v) - G.edgeSum U₂ (fun v => C v && !U₂ v) := hb2.2.2.2
  have hsum_nonneg : 0 ≤
      (G.edgeSum (fun u => U₁ u && U₂ u) (fun v => !X v) -
       G.edgeSum (fun u => U₁ u && U₂ u) (fun v => C v && !(U₁ v && U₂ v))) +
      (G.edgeSum (fun u => U₁ u || U₂ u) (fun v => !X v) -
       G.edgeSum (fun u => U₁ u || U₂ u) (fun v => C v && !(U₁ v || U₂ v))) := by omega
  by_cases hcap : G.edgeSum (fun u => U₁ u && U₂ u) (fun v => C v && !(U₁ v && U₂ v)) ≤
                  G.edgeSum (fun u => U₁ u && U₂ u) (fun v => !X v)
  · refine ⟨fun u => U₁ u && U₂ u,
      fun u hu => by simp [U₁] at hu; exact hu.1.1,
      fun u hu => by simp at hu; exact hb1.2.2.1 u hu.1,
      by simp [U₁, U₂, hb1.1, hb2.2.1],
      by simp [U₁, U₂, hb1.2.1, hb2.1],
      hcap⟩
  · have hcup : G.edgeSum (fun u => U₁ u || U₂ u) (fun v => C v && !(U₁ v || U₂ v)) ≤
                G.edgeSum (fun u => U₁ u || U₂ u) (fun v => !X v) := by omega
    refine ⟨fun u => U₁ u || U₂ u,
      fun u hu => by simp [U₁, U₂] at hu; rcases hu with ⟨h, _⟩ | ⟨h, _⟩ <;> exact h,
      fun u hu => by simp at hu; rcases hu with h | h; exact hb1.2.2.1 u h; exact hb2.2.2.1 u h,
      by simp [U₁, U₂, hb1.1],
      by simp [U₁, U₂, hb2.1],
      hcup⟩

/-- LEMMA C' (Degree-2 Component Supermodular Extraction — `R`-side, 100% symmetric!):
    If `C ⊆ R` has EXACTLY 2 boundary edges `(u₁, v₁)` and `(u₂, v₂)` to `W \ C`,
    and BOTH are broken by minimum `AK`-cuts `Y₁, Y₂`, then there exists a non-empty
    boundary-free subset `T ⊆ C` containing BOTH `u₁` and `u₂` such that
    `W(T, C \ T) ≤ W(T, V \ X)`! -/
theorem deg2_R_component_supermodular {colA colB : Fin c} {X W C Y₁ Y₂ : Fin n → Bool}
    {reg₁ reg₂ : Fin c → Bool}
    (hX : G.IsMinimalMinCut (regAB colA colB) X)
    (hWX : ∀ u, W u = true → X u = true)
    (hW_iso : ∀ u v, W u = true → X v = true → W v = false → G.w u v = 0)
    (hCW : ∀ u, C u = true → W u = true)
    (hC_noB : ∀ u, C u = true → G.bdy u ≠ some colB)
    (hreg1A : reg₁ colA = true) (hreg1B : reg₁ colB = false) (hY1 : G.IsMinCut reg₁ Y₁)
    (hreg2A : reg₂ colA = true) (hreg2B : reg₂ colB = false) (hY2 : G.IsMinCut reg₂ Y₂)
    {u₁ v₁ u₂ v₂ : Fin n} (hne_e : ¬(u₁ = u₂ ∧ v₁ = v₂))
    (hu1 : C u₁ = true) (hv1_in : W v₁ = true) (hv1_out : C v₁ = false) (hw1 : 0 < G.w u₁ v₁)
    (hu2 : C u₂ = true) (hv2_in : W v₂ = true) (hv2_out : C v₂ = false) (hw2 : 0 < G.w u₂ v₂)
    (hY1_u1 : Y₁ u₁ = false) (hY1_v1 : Y₁ v₁ = true)
    (hY2_u2 : Y₂ u₂ = false) (hY2_v2 : Y₂ v₂ = true)
    (huniq : ∀ u v, C u = true → W v = true → C v = false → 0 < G.w u v →
      (u = u₁ ∧ v = v₁) ∨ (u = u₂ ∧ v = v₂)) :
    ∃ T : Fin n → Bool,
      (∀ u, T u = true → C u = true) ∧
      (∀ u, T u = true → G.bdy u = none) ∧
      T u₁ = true ∧ T u₂ = true ∧
      G.edgeSum T (fun v => C v && !T v) ≤ G.edgeSum T (fun v => !X v) := by
  have hone : ∀ (Y : Fin n → Bool) (reg : Fin c → Bool),
      reg colA = true → reg colB = false → G.IsMinCut reg Y →
      ∀ (ua va ub vb : Fin n), ¬(ua = ub ∧ va = vb) →
        C ua = true → W va = true → C va = false → 0 < G.w ua va →
        C ub = true → W vb = true → C vb = false → 0 < G.w ub vb →
        Y ua = false → Y va = true →
        (∀ u v, C u = true → W v = true → C v = false → 0 < G.w u v →
          (u = ua ∧ v = va) ∨ (u = ub ∧ v = vb)) →
        let Z := fun u => C u && !Y u
        Z ua = true ∧ Z ub = true ∧
        (∀ u, Z u = true → G.bdy u = none) ∧
        G.w ua va - G.w ub vb ≤ G.edgeSum Z (fun v => !X v) - G.edgeSum Z (fun v => C v && !Z v) := by
    intro Y reg hrA hrB hY ua va ub vb hne hua hva_in hva_out hwa hub hvb_in hvb_out hwb hYua hYva hun Z
    have hZua : Z ua = true := by simp [Z, hua, hYua]
    have hZX : ∀ u, Z u = true → X u = true := fun u hu => by simp [Z] at hu; exact hWX u (hCW u hu.1)
    have hZbdy : ∀ u, Z u = true → G.bdy u = none := by
      intro u hu; simp [Z] at hu
      cases hbu : G.bdy u with
      | none => rfl
      | some k =>
        exfalso
        have hxk := hX.1.1 u k hbu; have hxu := hWX u (hCW u hu.1)
        simp [regAB, hxu] at hxk
        rcases hxk with rfl | rfl
        · have hyk := hY.1 u k hbu; simp [hrA, hu.2] at hyk
        · exact hC_noB u hu.1 hbu
    have hY_ub_vb : Y ub = false ∧ Y vb = false := Classical.byContradiction fun hnot => by
      have h_all_inY : ∀ u v, Z u = true → X v = true → Z v = false → 0 < G.w u v → Y v = true := by
        intro u v hu hxv hzv hpos
        simp [Z] at hu hzv
        by_cases hwv : W v = true
        · by_cases hcv : C v = true
          · exact hzv hcv
          · have hcvf : C v = false := by cases h : C v <;> simp_all
            rcases hun u v hu.1 hwv hcvf hpos with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · exact hYva
            · cases hyvb : Y v
              · exfalso; exact hnot ⟨hu.2, hyvb⟩
              · rfl
        · have hwvf : W v = false := by cases h : W v <;> simp_all
          have := hW_iso u v (hCW u hu.1) hxv hwvf; omega
      let Y' : Fin n → Bool := fun u => Y u || Z u
      have hhom : G.Homologous reg Y' := by
        intro u k hbu
        have hzf : Z u = false := by cases h : Z u; rfl; have := hZbdy u h; simp_all
        simp [Y', hzf, hY.1 u k hbu]
      have hopt := hY.2 Y' hhom
      have hdiff := G.cutWeight_union Y Z (fun u hu => by simp [Z] at hu; exact hu.2)
      change G.cutWeight Y' - G.cutWeight Y = G.edgeSum Z (fun v => !(Y v || Z v)) - G.edgeSum Z Y at hdiff
      have h1 : G.edgeSum Z (fun v => !(Y v || Z v)) ≤ G.edgeSum Z (fun v => !X v) := by
        apply G.edgeSum_le_of_pointwise
        intro u v hu hyv hpos; simp at hyv; refine ⟨hu, ?_⟩
        cases hxv : X v; rfl
        have := h_all_inY u v hu hxv hyv.2 hpos; simp [hyv.1] at this
      have h2 : G.edgeSum Z (fun v => X v && !Z v) ≤ G.edgeSum Z Y := by
        apply G.edgeSum_le_of_pointwise
        intro u v hu hxv hpos; simp at hxv
        exact ⟨hu, h_all_inY u v hu hxv.1 hxv.2 hpos⟩
      have hstrict := G.minimalMinCut_strict_interior hX hZX hZbdy ⟨ua, hZua⟩
      omega
    have hZub : Z ub = true := by simp [Z, hub, hY_ub_vb.1]
    let Y' : Fin n → Bool := fun u => Y u || Z u
    have hhom : G.Homologous reg Y' := by
      intro u k hbu
      have hzf : Z u = false := by cases h : Z u; rfl; have := hZbdy u h; simp_all
      simp [Y', hzf, hY.1 u k hbu]
    have hopt := hY.2 Y' hhom
    have hdiff := G.cutWeight_union Y Z (fun u hu => by simp [Z] at hu; exact hu.2)
    change G.cutWeight Y' - G.cutWeight Y = G.edgeSum Z (fun v => !(Y v || Z v)) - G.edgeSum Z Y at hdiff
    -- Bound 1: `edgeSum Z (!(Y || Z)) ≤ edgeSum Z (!X) + w ub vb`
    have h1 : G.edgeSum Z (fun v => !(Y v || Z v)) ≤ G.edgeSum Z (fun v => !X v) + G.w ub vb := by
      apply G.edgeSum_le_add_single
      intro u v hu hyv hpos
      simp at hyv
      cases hxv : X v
      · exact Or.inl (by simp)
      · right
        have huC : C u = true := by simp [Z] at hu; exact hu.1
        have hwv : W v = true := by
          cases hwv' : W v
          · exfalso; have := hW_iso u v (hCW u huC) hxv hwv'; omega
          · rfl
        have hcvf : C v = false := by
          cases hcv' : C v; rfl
          simp [Z, hcv', hyv.1] at hyv
        rcases hun u v huC hwv hcvf hpos with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exfalso; simp [hYva] at hyv
        · exact ⟨rfl, rfl⟩
    -- Bound 2: `edgeSum Z (C && !Z) + w ua va ≤ edgeSum Z Y`
    have h2 : G.edgeSum Z (fun v => C v && !Z v) + G.w ua va ≤ G.edgeSum Z Y := by
      rw [← G.edgeSum_single ua va]
      unfold edgeSum
      rw [← sumFin_add]
      apply sumFin_le; intro u
      rw [← sumFin_add]
      apply sumFin_le; intro v
      have hw := G.w_nonneg u v
      by_cases heq : u = ua ∧ v = va
      · obtain ⟨rfl, rfl⟩ := heq
        simp [hZua, hva_out, hYva]
      · have hdec : (decide (u = ua) && decide (v = va)) = false := by
          by_cases h1 : u = ua <;> by_cases h2 : v = va <;> simp_all
        simp [hdec]
        cases hu : Z u
        · simp
        · cases hcv : C v
          · cases hyv : Y v <;> simp [hw]
          · cases hzv : Z v
            · have hyv : Y v = true := by simp [Z, hcv] at hzv; exact hzv
              simp [hyv]
            · cases hyv : Y v <;> simp [hw]
    exact ⟨hZua, hZub, hZbdy, by omega⟩
  have hb1 := hone Y₁ reg₁ hreg1A hreg1B hY1 u₁ v₁ u₂ v₂ hne_e hu1 hv1_in hv1_out hw1 hu2 hv2_in hv2_out hw2 hY1_u1 hY1_v1 huniq
  have hb2 := hone Y₂ reg₂ hreg2A hreg2B hY2 u₂ v₂ u₁ v₁ (fun ⟨h1, h2⟩ => hne_e ⟨h1.symm, h2.symm⟩)
    hu2 hv2_in hv2_out hw2 hu1 hv1_in hv1_out hw1 hY2_u2 hY2_v2
    (fun u v h1 h2 h3 h4 => (huniq u v h1 h2 h3 h4).symm)
  let Z₁ : Fin n → Bool := fun u => C u && !Y₁ u
  let Z₂ : Fin n → Bool := fun u => C u && !Y₂ u
  have hsup := G.supermodular_interior C (fun v => !X v) Z₁ Z₂
    (fun u hu => by simp [Z₁] at hu; exact hu.1)
    (fun u hu => by simp [Z₂] at hu; exact hu.1)
  have h1 : G.w u₁ v₁ - G.w u₂ v₂ ≤ G.edgeSum Z₁ (fun v => !X v) - G.edgeSum Z₁ (fun v => C v && !Z₁ v) := hb1.2.2.2
  have h2 : G.w u₂ v₂ - G.w u₁ v₁ ≤ G.edgeSum Z₂ (fun v => !X v) - G.edgeSum Z₂ (fun v => C v && !Z₂ v) := hb2.2.2.2
  have hsum_nonneg : 0 ≤
      (G.edgeSum (fun u => Z₁ u && Z₂ u) (fun v => !X v) -
       G.edgeSum (fun u => Z₁ u && Z₂ u) (fun v => C v && !(Z₁ v && Z₂ v))) +
      (G.edgeSum (fun u => Z₁ u || Z₂ u) (fun v => !X v) -
       G.edgeSum (fun u => Z₁ u || Z₂ u) (fun v => C v && !(Z₁ v || Z₂ v))) := by omega
  by_cases hcap : G.edgeSum (fun u => Z₁ u && Z₂ u) (fun v => C v && !(Z₁ v && Z₂ v)) ≤
                  G.edgeSum (fun u => Z₁ u && Z₂ u) (fun v => !X v)
  · refine ⟨fun u => Z₁ u && Z₂ u,
      fun u hu => by simp [Z₁] at hu; exact hu.1.1,
      fun u hu => by simp at hu; exact hb1.2.2.1 u hu.1,
      by simp [Z₁, Z₂, hb1.1, hb2.2.1],
      by simp [Z₁, Z₂, hb1.2.1, hb2.1],
      hcap⟩
  · have hcup : G.edgeSum (fun u => Z₁ u || Z₂ u) (fun v => C v && !(Z₁ v || Z₂ v)) ≤
                G.edgeSum (fun u => Z₁ u || Z₂ u) (fun v => !X v) := by omega
    refine ⟨fun u => Z₁ u || Z₂ u,
      fun u hu => by simp [Z₁, Z₂] at hu; rcases hu with ⟨h, _⟩ | ⟨h, _⟩ <;> exact h,
      fun u hu => by simp at hu; rcases hu with h | h; exact hb1.2.2.1 u h; exact hb2.2.2.1 u h,
      by simp [Z₁, Z₂, hb1.1],
      by simp [Z₁, Z₂, hb2.1],
      hcup⟩

end UnicyclicProof
end WeightedGraph
end HolographicUnicyclic

/-! ## Section 4: Component Partition, Lemma D, Handshaking, and Existence of Directed `A → B` Path -/

namespace HolographicUnicyclic
namespace WeightedGraph

variable {n c : Nat} (G : WeightedGraph n c)

section MainUnicyclic
open Classical

theorem bool_eq_false_of_ne_true {b : Bool} (h : b ≠ true) : b = false := by
  cases b
  · rfl
  · exact absurd rfl h

/-- Every non-empty subset `P : Fin n → Bool` has a unique minimum-index element. -/
theorem exists_min_fin {P : Fin n → Bool} (hne : ∃ u, P u = true) :
    ∃ r : Fin n, P r = true ∧ ∀ v : Fin n, P v = true → r.val ≤ v.val := by
  -- Strong induction on `k := u.val`
  suffices h : ∀ (k : Nat) (u : Fin n), u.val = k → P u = true →
      ∃ r : Fin n, P r = true ∧ ∀ v : Fin n, P v = true → r.val ≤ v.val by
    obtain ⟨u, hu⟩ := hne
    exact h u.val u rfl hu
  intro k
  induction k using Nat.strongRecOn with
  | ind k ih =>
    intro u huk hpu
    by_cases hmin : ∀ v : Fin n, P v = true → u.val ≤ v.val
    · exact ⟨u, hpu, hmin⟩
    · have hex : ∃ v : Fin n, P v = true ∧ v.val < u.val := Classical.byContradiction fun hno =>
        hmin (fun v hv => Classical.byContradiction fun hlt =>
          hno ⟨v, hv, by omega⟩)
      obtain ⟨v, hpv, hlt⟩ := hex
      exact ih v.val (by omega) v rfl hpv

theorem sumFinNat_mul {m : Nat} (k : Nat) (f : Fin m → Nat) :
    sumFinNat m (fun i => k * f i) = k * sumFinNat m f := by
  induction m with
  | zero => simp [sumFinNat]
  | succ m ih => simp [sumFinNat, ih, Nat.mul_add]

/-- Sum of `f` over `Fin n` splits cleanly over a partition into canonical equivalence classes! -/
theorem sumFinNat_partition {m : Nat} (rep : Fin m → Fin m) (isRep : Fin m → Bool)
    (hrep_is : ∀ u, isRep (rep u) = true)
    (f : Fin m → Nat) :
    sumFinNat m f = sumFinNat m (fun r => if isRep r then sumFinNat m (fun u => if rep u = r then f u else 0) else 0) := by
  have h1 : sumFinNat m (fun r => if isRep r then sumFinNat m (fun u => if rep u = r then f u else 0) else 0) =
            sumFinNat m (fun r => sumFinNat m (fun u => if rep u = r then f u else 0)) := by
    apply sumFinNat_congr; intro r
    cases hr : isRep r
    · simp
      symm
      rw [sumFinNat_congr (g := fun _ => 0)]
      · exact sumFinNat_zero m
      · intro u
        by_cases heq : rep u = r
        · exfalso; have := hrep_is u; rw [heq, hr] at this; cases this
        · simp [heq]
    · simp
  rw [h1, sumFinNat_comm]
  symm
  apply sumFinNat_congr; intro u
  have h2 : sumFinNat m (fun r => if rep u = r then f u else 0) =
            sumFinNat m (fun r => if r = rep u then f u else 0) := by
    apply sumFinNat_congr; intro r
    by_cases h : r = rep u
    · subst h; simp
    · have h' : rep u ≠ r := Ne.symm h
      simp [h, h']
  rw [h2, sumFinNat_ite_eq]

/-- Integer-valued version of partition summation over `Fin m`. -/
theorem sumFin_partition {m : Nat} (rep : Fin m → Fin m) (isRep : Fin m → Bool)
    (hrep_is : ∀ u, isRep (rep u) = true)
    (f : Fin m → Int) :
    sumFin m f = sumFin m (fun r => if isRep r then sumFin m (fun u => if rep u = r then f u else 0) else 0) := by
  have h1 : sumFin m (fun r => if isRep r then sumFin m (fun u => if rep u = r then f u else 0) else 0) =
            sumFin m (fun r => sumFin m (fun u => if rep u = r then f u else 0)) := by
    apply sumFin_congr; intro r
    cases hr : isRep r
    · simp
      symm
      rw [sumFin_congr (g := fun _ => 0)]
      · exact sumFin_zero m
      · intro u
        by_cases heq : rep u = r
        · exfalso; have := hrep_is u; rw [heq, hr] at this; cases this
        · simp [heq]
    · simp
  rw [h1, sumFin_comm]
  symm
  apply sumFin_congr; intro u
  have h2 : sumFin m (fun r => if rep u = r then f u else 0) =
            sumFin m (fun r => if r = rep u then f u else 0) := by
    apply sumFin_congr; intro r
    by_cases h : r = rep u
    · subst h; simp
    · have h' : rep u ≠ r := Ne.symm h
      simp [h, h']
  rw [h2, sumFin_ite_eq]

/-- CORE UNIVERSAL THEOREM (Part I — Directed `A → B` Path in `D(W)` for `b₁(W) ≤ 1`):
    Let `X` be an inclusion-minimal minimum `AB`-cut and `W ⊆ X` a connected component of `G[X]`
    containing both an `A`-boundary vertex and a `B`-boundary vertex.
    If `W` has circuit rank `b₁(W) ≤ 1` (equivalently `2|E(W)| ≤ 2|V(W)|`), then there exists
    a directed path in `D(W)` from some `A`-boundary vertex in `W` to some `B`-boundary vertex in `W`! -/
theorem unicyclic_ew_exists_dirReach {colA colB : Fin c} {X W : Fin n → Bool}
    (hX : G.IsMinimalMinCut (regAB colA colB) X)
    (hWX : ∀ u, W u = true → X u = true)
    (hW_iso : ∀ u v, W u = true → X v = true → W v = false → G.w u v = 0)
    (hW_conn : ∀ u v, W u = true → W v = true → G.ReachIn W u v)
    (hW_A : ∃ a, W a = true ∧ G.bdy a = some colA)
    (hW_B : ∃ b, W b = true ∧ G.bdy b = some colB)
    (hUnicyclic : countPairs (fun u v => W u && W v && G.hasEdge u v) ≤ 2 * countFin n W) :
    ∃ a b, W a = true ∧ G.bdy a = some colA ∧ W b = true ∧ G.bdy b = some colB ∧
      G.DirReach colA colB W a b := by
  refine Classical.byContradiction fun hNoPath => ?_
  -- Define `R` = vertices of `W` reachable from `A ∩ W` in `D(W)`, and `S = W \ R`!
  let R : Fin n → Bool := fun u =>
    decide (W u = true ∧ ∃ a, W a = true ∧ G.bdy a = some colA ∧ G.DirReach colA colB W a u)
  let S : Fin n → Bool := fun u => W u && !R u
  have hRW : ∀ u, R u = true → W u = true := fun u hu => by simp [R] at hu; exact hu.1
  have hSW : ∀ u, S u = true → W u = true := fun u hu => by simp [S] at hu; exact hu.1
  have hRS_disj : ∀ u, ¬(R u = true ∧ S u = true) := fun u ⟨h1, h2⟩ => by simp [S, h1] at h2
  have hR_A : ∀ a, W a = true → G.bdy a = some colA → R a = true := fun a hwa hba => by
    simp [R, hwa]; exact ⟨a, hwa, hba, DirReach.refl a hwa⟩
  have hR_noB : ∀ u, R u = true → G.bdy u ≠ some colB := fun u hru hbu => by
    simp [R] at hru
    obtain ⟨hwu, a, hwa, hba, hreach⟩ := hru
    exact hNoPath ⟨a, u, hwa, hba, hwu, hbu, hreach⟩
  have hS_noA : ∀ u, S u = true → G.bdy u ≠ some colA := fun u hsu hba => by
    simp [S] at hsu
    have := hR_A u hsu.1 hba
    simp [this] at hsu
  have hR_ne : ∃ a, R a = true := by obtain ⟨a, hwa, hba⟩ := hW_A; exact ⟨a, hR_A a hwa hba⟩
  have hS_ne : ∃ b, S b = true := by
    obtain ⟨b, hwb, hbb⟩ := hW_B
    have hrf : R b = false := by
      cases hr : R b; rfl; exfalso; exact hR_noB b hr hbb
    exact ⟨b, by simp [S, hwb, hrf]⟩
  -- Every edge `(u, v)` from `R` to `S` is BROKEN (`¬ preord u v`), yielding a witness `(reg, Y)`!
  have hRS_broken : ∀ u v, R u = true → S v = true → 0 < G.w u v →
      ∃ (reg : Fin c → Bool) (Y : Fin n → Bool),
        reg colA = true ∧ reg colB = false ∧ G.IsMinCut reg Y ∧ Y u = false ∧ Y v = true := by
    intro u v hru hsv hpos
    have hnot_p : ¬ G.preord colA colB u v := by
      intro hp
      simp [R] at hru
      obtain ⟨_, a, hwa, hba, hreach⟩ := hru
      have hrv : R v = true := by
        simp [R, hSW v hsv]
        exact ⟨a, hwa, hba, DirReach.step hreach (hSW v hsv) hpos hp⟩
      exact hRS_disj v ⟨hrv, hsv⟩
    refine Classical.byContradiction fun hno => hnot_p fun reg Y hrA hrB hY hyv => ?_
    cases hyu : Y u
    · exfalso; exact hno ⟨reg, Y, hrA, hrB, hY, hyu, hyv⟩
    · rfl
  -- Partition `W` into connected components of `W[R]` and `W[S]`!
  let side : Fin n → (Fin n → Bool) := fun u => if R u then R else S
  have hside_self : ∀ u, W u = true → side u u = true := by
    intro u hwu; simp only [side]
    cases hru : R u
    · simp [S, hwu, hru]
    · exact hru
  have hside_eq : ∀ u v, W u = true → G.ReachIn (side u) u v → side v = side u := by
    intro u v hwu hreach
    have hv := G.ReachIn_right hreach
    simp only [side] at *
    cases hru : R u
    · simp [hru] at hv
      have hrv : R v = false := by cases hr : R v; rfl; exfalso; exact hRS_disj v ⟨hr, hv⟩
      simp [hrv]
    · simp [hru] at hv
      simp [hv]
  -- Define canonical component `compOf r` and canonical minimum-index representative `isRep r`!
  let compOf : Fin n → (Fin n → Bool) := fun r v =>
    if W r then decide (G.ReachIn (side r) r v) else false
  let isRep : Fin n → Bool := fun r =>
    decide (W r = true ∧ ∀ v : Fin n, G.ReachIn (side r) r v → r.val ≤ v.val)
  -- For every vertex `u ∈ W`, choose its canonical representative `repW u`; for `u ∉ W`, map to `u`!
  have hex_rep : ∀ u : Fin n, W u = true →
      ∃ r : Fin n, isRep r = true ∧ G.ReachIn (side r) r u := by
    intro u hwu
    have hne_c : ∃ v, decide (G.ReachIn (side u) u v) = true :=
      ⟨u, by simp; exact ReachIn.refl u (hside_self u hwu)⟩
    obtain ⟨r, hru_d, hmin⟩ := exists_min_fin hne_c
    have hru : G.ReachIn (side u) u r := by simpa using hru_d
    have hwr : W r = true := by
      have hsr := G.ReachIn_right hru
      simp only [side] at hsr
      cases h : R u <;> simp [h] at hsr
      · exact hSW r hsr
      · exact hRW r hsr
    have hse : side r = side u := hside_eq u r hwu hru
    have hru' : G.ReachIn (side r) r u := by rw [hse]; exact G.ReachIn_symm hru
    refine ⟨r, ?_, hru'⟩
    simp only [isRep, decide_eq_true_eq]
    refine ⟨hwr, fun v hrv => ?_⟩
    have huv : G.ReachIn (side u) u v := G.ReachIn_trans hru (by rw [← hse]; exact hrv)
    exact hmin v (by simp [huv])
  -- Define total function `rep : Fin n → Fin n` on `Fin n` (mapping `u ∉ W` to itself)
  let rep : Fin n → Fin n := fun u =>
    if hwu : W u = true then Classical.choose (hex_rep u hwu) else u
  let isRepAll : Fin n → Bool := fun r => if W r then isRep r else true
  have hrep_W : ∀ u (hwu : W u = true), isRep (rep u) = true ∧ G.ReachIn (side (rep u)) (rep u) u := by
    intro u hwu; simp only [rep, hwu, ↓reduceDIte]; exact Classical.choose_spec (hex_rep u hwu)
  have hrep_uniq : ∀ r₁ r₂ u, isRep r₁ = true → isRep r₂ = true →
      G.ReachIn (side r₁) r₁ u → G.ReachIn (side r₂) r₂ u → r₁ = r₂ := by
    intro r₁ r₂ u hr1 hr2 h1 h2
    simp only [isRep, decide_eq_true_eq] at hr1 hr2
    have hse1 : side u = side r₁ := hside_eq r₁ u hr1.1 h1
    have hse2 : side u = side r₂ := hside_eq r₂ u hr2.1 h2
    have hse : side r₁ = side r₂ := hse1.symm.trans hse2
    have h12 : G.ReachIn (side r₁) r₁ r₂ := G.ReachIn_trans h1 (G.ReachIn_symm (by rw [hse]; exact h2))
    have h21 : G.ReachIn (side r₂) r₂ r₁ := by rw [← hse]; exact G.ReachIn_symm h12
    have hle1 := hr1.2 r₂ h12
    have hle2 := hr2.2 r₁ h21
    exact Fin.ext (by omega)
  have hrep_eq_iff : ∀ r u, isRep r = true → (W u = true ∧ rep u = r ↔ compOf r u = true) := by
    intro r u hr
    have hwr : W r = true := by simp only [isRep, decide_eq_true_eq] at hr; exact hr.1
    simp only [compOf, hwr, ↓reduceIte, decide_eq_true_eq]
    constructor
    · rintro ⟨hwu, rfl⟩; exact (hrep_W u hwu).2
    · intro hru
      have hwu : W u = true := by
        have hsu := G.ReachIn_right hru
        simp only [side] at hsu
        cases h : R r <;> simp [h] at hsu
        · exact hSW u hsu
        · exact hRW u hsu
      refine ⟨hwu, ?_⟩
      exact hrep_uniq (rep u) r u (hrep_W u hwu).1 hr (hrep_W u hwu).2 hru
  have hrepAll_is : ∀ u, isRepAll (rep u) = true := by
    intro u
    by_cases hwu : W u = true
    · have h1 := (hrep_W u hwu).1
      have hwr : W (rep u) = true := by simp only [isRep, decide_eq_true_eq] at h1; exact h1.1
      simp [isRepAll, hwr, h1]
    · have hwuf : W u = false := by cases h : W u <;> simp_all
      simp [rep, isRepAll, hwuf]
  -- Check key properties of each component `compOf r` (for `isRep r = true`):
  have hcomp_W : ∀ r u, compOf r u = true → W u = true := by
    intro r u hu
    by_cases hwr : W r = true
    · simp [compOf, hwr] at hu
      have hsu := G.ReachIn_right hu
      simp only [side] at hsu
      cases h : R r <;> simp [h] at hsu
      · exact hSW u hsu
      · exact hRW u hsu
    · simp [compOf, hwr] at hu
  have hcomp_side : ∀ r u, isRep r = true → compOf r u = true → R u = R r := by
    intro r u hr hu
    have hwr : W r = true := by simp only [isRep, decide_eq_true_eq] at hr; exact hr.1
    simp only [compOf, hwr, ↓reduceIte, decide_eq_true_eq] at hu
    have hsu := G.ReachIn_right hu
    simp only [side] at hsu
    cases hrr : R r <;> simp [hrr] at hsu
    · cases hru : R u; rfl; exfalso; exact hRS_disj u ⟨hru, hsu⟩
    · exact hsu
  -- Any edge `(u, v)` in `W` leaving `compOf r` goes to the OPPOSITE side (`R u ≠ R v`)!
  have hcomp_cut_opp : ∀ r u v, isRep r = true → compOf r u = true → W v = true → compOf r v = false →
      0 < G.w u v → R u ≠ R v := by
    intro r u v hr hu hwv hv_out hpos heq
    have hwr : W r = true := by simp only [isRep, decide_eq_true_eq] at hr; exact hr.1
    have hru_rr := hcomp_side r u hr hu
    have hreach_u : G.ReachIn (side r) r u := by simpa [compOf, hwr] using hu
    have hsv : side r v = true := by
      simp only [side]
      cases hrr : R r
      · simp [S, hwv, ← heq, hru_rr, hrr]
      · simp [← heq, hru_rr, hrr]
    have hreach_v : G.ReachIn (side r) r v := ReachIn.step hreach_u hsv hpos
    have : compOf r v = true := by simp [compOf, hwr, hreach_v]
    simp [this] at hv_out
  -- Define boundary degree `cutDeg r` of component `compOf r` in `W`!
  let cutDeg : Fin n → Nat := fun r =>
    countPairs (fun u v => compOf r u && W v && !compOf r v && G.hasEdge u v)
  -- STEP 1: Every component `r` (`isRep r = true`) has `cutDeg r ≥ 1` (since `W` is connected and `R, S` non-empty!)
  have hdeg_ge1 : ∀ r, isRep r = true → 1 ≤ cutDeg r := by
    intro r hr
    have hwr : W r = true := by simp only [isRep, decide_eq_true_eq] at hr; exact hr.1
    have hcr : compOf r r = true := by simp [compOf, hwr, ReachIn.refl r (hside_self r hwr)]
    -- Find a vertex `t ∈ W \ compOf r` (from the opposite side!)
    have hex_out : ∃ t, W t = true ∧ compOf r t = false := by
      cases hrr : R r
      · obtain ⟨a, ha⟩ := hR_ne
        refine ⟨a, hRW a ha, ?_⟩
        cases hca : compOf r a
        · rfl
        · exfalso; have := hcomp_side r a hr hca; simp [hrr, ha] at this
      · obtain ⟨b, hb⟩ := hS_ne
        refine ⟨b, hSW b hb, ?_⟩
        cases hcb : compOf r b
        · rfl
        · exfalso
          have hside_b := hcomp_side r b hr hcb
          have hbf : R b = false := by
            cases h : R b
            · rfl
            · exfalso; exact hRS_disj b ⟨h, hb⟩
          simp [hrr, hbf] at hside_b
    obtain ⟨t, hwt, hct⟩ := hex_out
    have hpath := hW_conn r t hwr hwt
    have hex_e : ∃ u v, compOf r u = true ∧ W v = true ∧ compOf r v = false ∧ 0 < G.w u v := by
      clear hwt
      induction hpath with
      | refl _ => simp [hcr] at hct
      | step hrv hwv he ih =>
        cases hcv : compOf r _
        · exact ih hcv
        · exact ⟨_, _, hcv, hwv, hct, he⟩
    obtain ⟨u, v, hu, hwv, hvf, hpos⟩ := hex_e
    exact countPairs_pos_of_exists ⟨u, v, by simp [hu, hwv, hvf, WeightedGraph.hasEdge, hpos]⟩
  -- STEP 2 (LEMMA B): Every component `r` (`isRep r = true`) has `cutDeg r ≠ 1`, hence `2 ≤ cutDeg r`!
  have hdeg_ge2 : ∀ r, isRep r = true → 2 ≤ cutDeg r := by
    intro r hr
    have hge1 := hdeg_ge1 r hr
    by_cases h1 : cutDeg r = 1
    · exfalso
      obtain ⟨v₁, u₁, hvu1, huniq1⟩ := countPairs_eq_one_elim h1
      simp only [Bool.and_eq_true, Bool.not_eq_true', WeightedGraph.hasEdge, decide_eq_true_eq] at hvu1
      obtain ⟨⟨⟨hv1, hu1_W⟩, hu1_out⟩, hpos1⟩ := hvu1
      have huniq' : ∀ v u, compOf r v = true → W u = true → compOf r u = false → 0 < G.w v u → v = v₁ ∧ u = u₁ := by
        intro v u hv huW huO hp
        exact huniq1 v u (by simp [hv, huW, huO, WeightedGraph.hasEdge, hp])
      have hopp := hcomp_cut_opp r v₁ u₁ hr hv1 hu1_W hu1_out hpos1
      cases hrr : R r
      · -- `compOf r ⊆ S`: `v₁ ∈ S`, `u₁ ∈ R`!
        have hv1_R : R v₁ = false := by rw [hcomp_side r v₁ hr hv1, hrr]
        have hu1_R : R u₁ = true := by cases h : R u₁; exfalso; exact hopp (by rw [hv1_R, h]); rfl
        have hv1_S : S v₁ = true := by simp [S, hcomp_W r v₁ hv1, hv1_R]
        have hpos1' : 0 < G.w u₁ v₁ := by rw [G.w_sym]; exact hpos1
        obtain ⟨reg, Y, hrA, hrB, hY, hYu1, hYv1⟩ := hRS_broken u₁ v₁ hu1_R hv1_S hpos1'
        exact G.no_deg1_S_component hX hWX hW_iso (hcomp_W r)
          (fun u hu => hS_noA u (by simp [S, hcomp_W r u hu, hcomp_side r u hr hu, hrr]))
          hrA hrB hY hv1 hu1_W hu1_out hYv1 hYu1 huniq'
      · -- `compOf r ⊆ R`: `v₁ ∈ R`, `u₁ ∈ S`!
        have hv1_R : R v₁ = true := by rw [hcomp_side r v₁ hr hv1, hrr]
        have hu1_R : R u₁ = false := by cases h : R u₁; rfl; exfalso; exact hopp (by rw [hv1_R, h])
        have hu1_S : S u₁ = true := by simp [S, hu1_W, hu1_R]
        obtain ⟨reg, Y, hrA, hrB, hY, hYv1, hYu1⟩ := hRS_broken v₁ u₁ hv1_R hu1_S hpos1
        exact G.no_deg1_R_component hX hWX hW_iso (hcomp_W r)
          (fun u hu => hR_noB u (by rw [hcomp_side r u hr hu, hrr]))
          hrA hrB hY hv1 hu1_W hu1_out hYv1 hYu1 huniq'
    · omega
  -- STEP 3 (LEMMA D): It is IMPOSSIBLE for every component `r` (`isRep r = true`) to have `cutDeg r = 2`!
  have hex_ge3 : ∃ r, isRep r = true ∧ 3 ≤ cutDeg r := Classical.byContradiction fun hno3 => by
    have hall2 : ∀ r, isRep r = true → cutDeg r = 2 := by
      intro r hr
      have hge2 := hdeg_ge2 r hr
      have hlt3 : ¬ (3 ≤ cutDeg r) := fun h3 => hno3 ⟨r, hr, h3⟩
      omega
    -- By Lemma C, EVERY component `r` (`isRep r = true`) admits a boundary-free `T_r ⊆ compOf r`
    -- containing BOTH boundary endpoints of `compOf r` with `edgeSum T_r (compOf r \ T_r) ≤ edgeSum T_r (!X)`!
    have hex_T : ∀ r, isRep r = true →
        ∃ T : Fin n → Bool,
          (∀ u, T u = true → compOf r u = true) ∧
          (∀ u, T u = true → G.bdy u = none) ∧
          (∀ u v, compOf r u = true → W v = true → compOf r v = false → 0 < G.w u v → T u = true) ∧
          G.edgeSum T (fun v => compOf r v && !T v) ≤ G.edgeSum T (fun v => !X v) := by
      intro r hr
      obtain ⟨v₁, u₁, v₂, u₂, hne_e, hvu1, hvu2, huniq2⟩ := countPairs_eq_two_elim (hall2 r hr)
      simp only [Bool.and_eq_true, Bool.not_eq_true', WeightedGraph.hasEdge, decide_eq_true_eq] at hvu1 hvu2
      obtain ⟨⟨⟨hv1, hu1_W⟩, hu1_out⟩, hpos1⟩ := hvu1
      obtain ⟨⟨⟨hv2, hu2_W⟩, hu2_out⟩, hpos2⟩ := hvu2
      have huniq' : ∀ v u, compOf r v = true → W u = true → compOf r u = false → 0 < G.w v u →
          (v = v₁ ∧ u = u₁) ∨ (v = v₂ ∧ u = u₂) := fun v u hv huW huO hp =>
        huniq2 v u (by simp [hv, huW, huO, WeightedGraph.hasEdge, hp])
      have hopp1 := hcomp_cut_opp r v₁ u₁ hr hv1 hu1_W hu1_out hpos1
      have hopp2 := hcomp_cut_opp r v₂ u₂ hr hv2 hu2_W hu2_out hpos2
      cases hrr : R r
      · -- `compOf r ⊆ S`!
        have hv1_R : R v₁ = false := by rw [hcomp_side r v₁ hr hv1, hrr]
        have hv2_R : R v₂ = false := by rw [hcomp_side r v₂ hr hv2, hrr]
        have hu1_R : R u₁ = true := by cases h : R u₁; exfalso; exact hopp1 (by rw [hv1_R, h]); rfl
        have hu2_R : R u₂ = true := by cases h : R u₂; exfalso; exact hopp2 (by rw [hv2_R, h]); rfl
        have hv1_S : S v₁ = true := by simp [S, hcomp_W r v₁ hv1, hv1_R]
        have hv2_S : S v₂ = true := by simp [S, hcomp_W r v₂ hv2, hv2_R]
        obtain ⟨reg₁, Y₁, hr1A, hr1B, hY1, hY1u1, hY1v1⟩ := hRS_broken u₁ v₁ hu1_R hv1_S (by rw [G.w_sym]; exact hpos1)
        obtain ⟨reg₂, Y₂, hr2A, hr2B, hY2, hY2u2, hY2v2⟩ := hRS_broken u₂ v₂ hu2_R hv2_S (by rw [G.w_sym]; exact hpos2)
        obtain ⟨T, hTC, hTbdy, hTv1, hTv2, hineq⟩ :=
          G.deg2_S_component_supermodular hX hWX hW_iso (hcomp_W r)
            (fun u hu => hS_noA u (by simp [S, hcomp_W r u hu, hcomp_side r u hr hu, hrr]))
            hr1A hr1B hY1 hr2A hr2B hY2 hne_e hv1 hu1_W hu1_out hpos1 hv2 hu2_W hu2_out hpos2
            hY1v1 hY1u1 hY2v2 hY2u2 huniq'
        refine ⟨T, hTC, hTbdy, fun u v hu hwv hvo hp => ?_, hineq⟩
        rcases huniq' u v hu hwv hvo hp with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> assumption
      · -- `compOf r ⊆ R`!
        have hv1_R : R v₁ = true := by rw [hcomp_side r v₁ hr hv1, hrr]
        have hv2_R : R v₂ = true := by rw [hcomp_side r v₂ hr hv2, hrr]
        have hu1_R : R u₁ = false := by cases h : R u₁; rfl; exfalso; exact hopp1 (by rw [hv1_R, h])
        have hu2_R : R u₂ = false := by cases h : R u₂; rfl; exfalso; exact hopp2 (by rw [hv2_R, h])
        have hu1_S : S u₁ = true := by simp [S, hu1_W, hu1_R]
        have hu2_S : S u₂ = true := by simp [S, hu2_W, hu2_R]
        obtain ⟨reg₁, Y₁, hr1A, hr1B, hY1, hY1v1, hY1u1⟩ := hRS_broken v₁ u₁ hv1_R hu1_S hpos1
        obtain ⟨reg₂, Y₂, hr2A, hr2B, hY2, hY2v2, hY2u2⟩ := hRS_broken v₂ u₂ hv2_R hu2_S hpos2
        obtain ⟨T, hTC, hTbdy, hTv1, hTv2, hineq⟩ :=
          G.deg2_R_component_supermodular hX hWX hW_iso (hcomp_W r)
            (fun u hu => hR_noB u (by rw [hcomp_side r u hr hu, hrr]))
            hr1A hr1B hY1 hr2A hr2B hY2 hne_e hv1 hu1_W hu1_out hpos1 hv2 hu2_W hu2_out hpos2
            hY1v1 hY1u1 hY2v2 hY2u2 huniq'
        refine ⟨T, hTC, hTbdy, fun u v hu hwv hvo hp => ?_, hineq⟩
        rcases huniq' u v hu hwv hvo hp with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> assumption
    -- Assemble global disjoint union `T_all := ⋃_r T_r`!
    let Tcomp : Fin n → (Fin n → Bool) := fun r =>
      if hr : isRep r = true then Classical.choose (hex_T r hr) else (fun _ => false)
    let Tall : Fin n → Bool := fun u =>
      if W u then Tcomp (rep u) u else false
    have hTcomp_spec : ∀ r (hr : isRep r = true),
        (∀ u, Tcomp r u = true → compOf r u = true) ∧
        (∀ u, Tcomp r u = true → G.bdy u = none) ∧
        (∀ u v, compOf r u = true → W v = true → compOf r v = false → 0 < G.w u v → Tcomp r u = true) ∧
        G.edgeSum (Tcomp r) (fun v => compOf r v && !Tcomp r v) ≤ G.edgeSum (Tcomp r) (fun v => !X v) := by
      intro r hr; simp only [Tcomp, hr, ↓reduceDIte]; exact Classical.choose_spec (hex_T r hr)
    -- `Tall` is non-empty, contained in `W ⊆ X`, and boundary-free!
    have hTall_W : ∀ u, Tall u = true → W u = true := by
      intro u hu; cases hwu : W u; simp [Tall, hwu] at hu; rfl
    have hTall_X : ∀ u, Tall u = true → X u = true := fun u hu => hWX u (hTall_W u hu)
    have hTall_bdy : ∀ u, Tall u = true → G.bdy u = none := by
      intro u hu
      have hwu := hTall_W u hu
      simp [Tall, hwu] at hu
      exact (hTcomp_spec (rep u) (hrep_W u hwu).1).2.1 u hu
    have hTall_ne : ∃ u, Tall u = true := by
      obtain ⟨a, ha⟩ := hR_ne
      have hwa := hRW a ha
      let r0 := rep a
      have hr0 : isRep r0 = true := (hrep_W a hwa).1
      have hdeg := hall2 r0 hr0
      obtain ⟨v₁, u₁, _, _, _, hvu1, _, _⟩ := countPairs_eq_two_elim hdeg
      simp only [Bool.and_eq_true, Bool.not_eq_true', WeightedGraph.hasEdge, decide_eq_true_eq] at hvu1
      obtain ⟨⟨⟨hv1, hu1_W⟩, hu1_out⟩, hpos1⟩ := hvu1
      have hTv1 : Tcomp r0 v₁ = true := (hTcomp_spec r0 hr0).2.2.1 v₁ u₁ hv1 hu1_W hu1_out hpos1
      have hrep_v1 : W v₁ = true ∧ rep v₁ = r0 := (hrep_eq_iff r0 v₁ hr0).mpr hv1
      exact ⟨v₁, by simp [Tall, hrep_v1.1, hrep_v1.2, hTv1]⟩
    -- KEY: Every positive edge from `Tall` to `X \ Tall` stays INSIDE the SAME component `compOf (rep u)`!
    have hTall_same_comp : ∀ u v, Tall u = true → X v = true → Tall v = false → 0 < G.w u v →
        compOf (rep u) v = true ∧ Tcomp (rep u) v = false := by
      intro u v hu hxv hvf hpos
      have hwu := hTall_W u hu
      have hwv : W v = true := by
        cases hwv' : W v
        · exfalso; have := hW_iso u v hwu hxv hwv'; omega
        · rfl
      have hru : isRep (rep u) = true := (hrep_W u hwu).1
      have hrv : isRep (rep v) = true := (hrep_W v hwv).1
      have hcu : compOf (rep u) u = true := (hrep_eq_iff (rep u) u hru).mp ⟨hwu, rfl⟩
      have hcv : compOf (rep v) v = true := (hrep_eq_iff (rep v) v hrv).mp ⟨hwv, rfl⟩
      by_cases hsame : compOf (rep u) v = true
      · have hrep_eq : rep v = rep u := ((hrep_eq_iff (rep u) v hru).mpr hsame).2
        refine ⟨hsame, ?_⟩
        simp [Tall, hwv, hrep_eq] at hvf
        exact hvf
      · -- Different components! Then `(v, u)` is a boundary edge of `compOf (rep v)` -> `v ∈ Tcomp (rep v) ⊆ Tall`, contradiction!
        exfalso
        have hu_out : compOf (rep v) u = false := by
          cases h : compOf (rep v) u
          · rfl
          · exfalso
            have heq_r : rep u = rep v := ((hrep_eq_iff (rep v) u hrv).mpr h).2
            rw [heq_r] at hsame; exact hsame hcv
        have hTv : Tcomp (rep v) v = true :=
          (hTcomp_spec (rep v) hrv).2.2.1 v u hcv hwu hu_out (by rw [G.w_sym]; exact hpos)
        have : Tall v = true := by simp [Tall, hwv, hTv]
        simp [this] at hvf
    -- Sum `edgeSum Tall (X \ Tall)` and `edgeSum Tall (!X)` over canonical representatives!
    have hLHS : G.edgeSum Tall (fun v => X v && !Tall v) ≤
        sumFin n (fun r => if isRep r then G.edgeSum (Tcomp r) (fun v => compOf r v && !Tcomp r v) else 0) := by
      unfold edgeSum
      rw [sumFin_partition rep isRepAll hrepAll_is]
      apply sumFin_le; intro r
      by_cases hwr : W r = true
      · simp only [isRepAll, hwr, ↓reduceIte]
        cases hr : isRep r
        · simp
        · simp only [↓reduceIte]
          apply sumFin_le; intro u
          by_cases hrep_u : rep u = r
          · simp only [hrep_u, ↓reduceIte]
            apply sumFin_le; intro v
            have hw := G.w_nonneg u v
            by_cases hpos : 0 < G.w u v
            · by_cases htu : Tall u = true
              · have hwu := hTall_W u htu
                have htru : Tcomp r u = true := by simp only [Tall, hwu, ↓reduceIte, hrep_u] at htu; exact htu
                by_cases hxv : X v = true
                · by_cases htv_all : Tall v = true
                  · simp only [htu, hxv, htv_all, Bool.not_true, Bool.and_false, Bool.false_eq_true, ↓reduceIte]
                    split <;> omega
                  · have htvf := bool_eq_false_of_ne_true htv_all
                    obtain ⟨hcv, htv⟩ := hTall_same_comp u v htu hxv htvf hpos
                    rw [hrep_u] at hcv htv
                    simp only [htu, hxv, htvf, Bool.not_false, Bool.and_true, htru, hcv, htv, ↓reduceIte]
                    omega
                · have hxvf := bool_eq_false_of_ne_true hxv
                  simp only [hxvf, Bool.false_and, Bool.and_false, Bool.false_eq_true, ↓reduceIte]
                  split <;> omega
              · have htuf := bool_eq_false_of_ne_true htu
                simp only [htuf, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
                split <;> omega
            · have hw0 : G.w u v = 0 := by omega
              simp only [hw0, ite_self]; omega
          · simp only [hrep_u, ↓reduceIte]
            apply sumFin_nonneg; intro v
            have hw := G.w_nonneg u v
            split <;> omega
      · have hwrf := bool_eq_false_of_ne_true hwr
        have hrf : isRep r = false := by simp only [isRep, hwrf, Bool.false_eq_true, false_and, decide_false]
        simp only [isRepAll, hwrf, Bool.false_eq_true, ↓reduceIte, hrf]
        rw [sumFin_congr (g := fun _ => 0)]
        · rw [sumFin_zero]; omega
        · intro u
          by_cases hrep_u : rep u = r
          · have hwuf : W u = false := by
              cases hwu : W u
              · rfl
              · exfalso; have h1 := (hrep_W u hwu).1; rw [hrep_u] at h1; rw [hrf] at h1; cases h1
            have htuf : Tall u = false := by simp only [Tall, hwuf, Bool.false_eq_true, ↓reduceIte]
            simp only [hrep_u, ↓reduceIte, htuf, Bool.false_and, Bool.false_eq_true, sumFin_zero]
          · simp only [hrep_u, ↓reduceIte]
    have hRHS : G.edgeSum Tall (fun v => !X v) =
        sumFin n (fun r => if isRep r then G.edgeSum (Tcomp r) (fun v => !X v) else 0) := by
      unfold edgeSum
      rw [sumFin_partition rep isRepAll hrepAll_is]
      apply sumFin_congr; intro r
      by_cases hwr : W r = true
      · simp only [isRepAll, hwr, ↓reduceIte]
        cases hr : isRep r
        · simp only [Bool.false_eq_true, ↓reduceIte]
        · simp only [↓reduceIte]
          apply sumFin_congr; intro u
          by_cases hrep_u : rep u = r
          · simp only [hrep_u, ↓reduceIte]
            by_cases hwu : W u = true
            · have hteq : Tall u = Tcomp r u := by simp only [Tall, hwu, ↓reduceIte, hrep_u]
              simp only [hteq]
            · have hwuf := bool_eq_false_of_ne_true hwu
              have htu_f : Tcomp r u = false := by
                cases h : Tcomp r u
                · rfl
                · exfalso; have h1 := hcomp_W r u ((hTcomp_spec r hr).1 u h); rw [hwuf] at h1; cases h1
              have htall_f : Tall u = false := by simp only [Tall, hwuf, Bool.false_eq_true, ↓reduceIte]
              simp only [htall_f, htu_f]
          · simp only [hrep_u, ↓reduceIte]
            have htu_f : Tcomp r u = false := by
              cases h : Tcomp r u
              · rfl
              · exfalso; have hc := (hTcomp_spec r hr).1 u h
                have h2 := ((hrep_eq_iff r u hr).mpr hc).2
                exact hrep_u h2
            simp only [htu_f, Bool.false_and, Bool.false_eq_true, ↓reduceIte, sumFin_zero]
      · have hwrf := bool_eq_false_of_ne_true hwr
        have hrf : isRep r = false := by simp only [isRep, hwrf, Bool.false_eq_true, false_and, decide_false]
        simp only [isRepAll, hwrf, Bool.false_eq_true, ↓reduceIte, hrf]
        rw [sumFin_congr (g := fun _ => 0)]
        · exact sumFin_zero n
        · intro u
          by_cases hrep_u : rep u = r
          · have hwuf : W u = false := by
              cases hwu : W u
              · rfl
              · exfalso; have h1 := (hrep_W u hwu).1; rw [hrep_u] at h1; rw [hrf] at h1; cases h1
            have htall_f : Tall u = false := by simp only [Tall, hwuf, Bool.false_eq_true, ↓reduceIte]
            simp only [hrep_u, ↓reduceIte, htall_f, Bool.false_and, Bool.false_eq_true, sumFin_zero]
          · simp only [hrep_u, ↓reduceIte]
    have hsum_le : sumFin n (fun r => if isRep r then G.edgeSum (Tcomp r) (fun v => compOf r v && !Tcomp r v) else 0) ≤
        sumFin n (fun r => if isRep r then G.edgeSum (Tcomp r) (fun v => !X v) else 0) := by
      apply sumFin_le; intro r
      cases hr : isRep r
      · simp
      · simp [(hTcomp_spec r hr).2.2.2]
    have hstrict := G.minimalMinCut_strict_interior hX hTall_X hTall_bdy hTall_ne
    omega
  -- STEP 4 (HANDSHAKING): Combine `cutDeg r ≥ 2`, `∃ r0, cutDeg r0 ≥ 3`, evenness of `∑ cutDeg`,
  -- and `connected_ordered_edges_ge` to derive `countPairs (W-edges) ≥ 2 * |W| + 2`, contradicting `hUnicyclic`!
  -- 4a. Vertex count partition: `countFin n W = ∑_{isRep r} countFin n (compOf r)`
  have hV_part : countFin n W = sumFinNat n (fun r => if isRep r then countFin n (compOf r) else 0) := by
    rw [countFin_eq_sumFinNat, sumFinNat_partition rep isRepAll hrepAll_is]
    apply sumFinNat_congr; intro r
    by_cases hwr : W r = true
    · simp only [isRepAll, hwr, ↓reduceIte]
      cases hr : isRep r
      · simp
      · simp only [↓reduceIte, countFin_eq_sumFinNat]
        apply sumFinNat_congr; intro u
        by_cases hwu : W u = true
        · by_cases hrep_u : rep u = r
          · have hc : compOf r u = true := (hrep_eq_iff r u hr).mp ⟨hwu, hrep_u⟩
            simp [hwu, hrep_u, hc]
          · have hcf : compOf r u = false := by
              cases h : compOf r u; rfl
              exfalso; exact hrep_u ((hrep_eq_iff r u hr).mpr h).2
            simp [hrep_u, hcf]
        · have hwuf := bool_eq_false_of_ne_true hwu
          have hcf : compOf r u = false := by
            cases h : compOf r u; rfl; exfalso; have h1 := hcomp_W r u h; rw [hwuf] at h1; cases h1
          simp only [hwuf, hcf, Bool.false_eq_true, ↓reduceIte, ite_self]
    · have hwrf := bool_eq_false_of_ne_true hwr
      have hrf : isRep r = false := by simp only [isRep, hwrf, Bool.false_eq_true, false_and, decide_false]
      simp only [isRepAll, hwrf, Bool.false_eq_true, ↓reduceIte, hrf]
      rw [sumFinNat_congr (g := fun _ => 0)]
      · exact sumFinNat_zero n
      · intro u
        by_cases hrep_u : rep u = r
        · have hwuf : W u = false := by
            cases hwu : W u; rfl
            exfalso; have h1 := (hrep_W u hwu).1; rw [hrep_u] at h1; rw [hrf] at h1; cases h1
          simp only [hrep_u, ↓reduceIte, hwuf, Bool.false_eq_true]
        · simp only [hrep_u, ↓reduceIte]
  -- 4b. Edge count partition: `countPairs (W-edges) = ∑_{isRep r} (intEdges r + cutDeg r)`
  let intEdges : Fin n → Nat := fun r =>
    countPairs (fun u v => compOf r u && compOf r v && G.hasEdge u v)
  have hE_part : countPairs (fun u v => W u && W v && G.hasEdge u v) =
      sumFinNat n (fun r => if isRep r then intEdges r + cutDeg r else 0) := by
    unfold countPairs
    rw [sumFinNat_partition rep isRepAll hrepAll_is]
    apply sumFinNat_congr; intro r
    by_cases hwr : W r = true
    · simp only [isRepAll, hwr, ↓reduceIte]
      cases hr : isRep r
      · simp only [Bool.false_eq_true, ↓reduceIte]
      · simp only [↓reduceIte, intEdges, cutDeg, countPairs]
        rw [← sumFinNat_add]
        apply sumFinNat_congr; intro u
        by_cases hcu : compOf r u = true
        · have hru_eq := (hrep_eq_iff r u hr).mpr hcu
          simp only [hru_eq.2, ↓reduceIte, hru_eq.1, hcu, Bool.true_and]
          rw [← countFin_disjoint_or (by intro v ⟨h1, h2⟩; simp at h1 h2; simp [h1.1] at h2)]
          apply countFin_congr; intro v
          cases hcv : compOf r v
          · simp
          · simp [hcomp_W r v hcv]
        · have hcuf := bool_eq_false_of_ne_true hcu
          have hrep_ne : rep u ≠ r := fun heq => by
            by_cases hwu : W u = true
            · have h1 := (hrep_eq_iff r u hr).mp ⟨hwu, heq⟩; rw [hcuf] at h1; cases h1
            · have hwuf := bool_eq_false_of_ne_true hwu
              simp only [rep, hwuf, Bool.false_eq_true, ↓reduceDIte] at heq
              subst heq; rw [hwuf] at hwr; cases hwr
          simp only [hrep_ne, ↓reduceIte, hcuf, Bool.false_and, countFin_false]
    · have hwrf := bool_eq_false_of_ne_true hwr
      have hrf : isRep r = false := by simp only [isRep, hwrf, Bool.false_eq_true, false_and, decide_false]
      simp only [isRepAll, hwrf, Bool.false_eq_true, ↓reduceIte, hrf]
      rw [sumFinNat_congr (g := fun _ => 0)]
      · exact sumFinNat_zero n
      · intro u
        by_cases hrep_u : rep u = r
        · have hwuf : W u = false := by
            cases hwu : W u; rfl
            exfalso; have h1 := (hrep_W u hwu).1; rw [hrep_u] at h1; rw [hrf] at h1; cases h1
          simp only [hrep_u, ↓reduceIte, hwuf, Bool.false_and, countFin_false]
        · simp only [hrep_u, ↓reduceIte]
  -- 4c. Evenness of `∑_{isRep r} cutDeg r = 2 * countPairs (R-to-S edges)`!
  have hCut_even : sumFinNat n (fun r => if isRep r then cutDeg r else 0) =
      2 * countPairs (fun u v => R u && S v && G.hasEdge u v) := by
    have hRS_eq : countPairs (fun u v => (R u && S v || S u && R v) && G.hasEdge u v) =
        2 * countPairs (fun u v => R u && S v && G.hasEdge u v) := by
      have hsplit : ∀ u v, ((R u && S v || S u && R v) && G.hasEdge u v) =
          ((R u && S v && G.hasEdge u v) || (S u && R v && G.hasEdge u v)) := by
        intro u v; cases R u <;> cases S v <;> cases S u <;> cases R v <;> cases G.hasEdge u v <;> rfl
      rw [countPairs_congr hsplit, countPairs_disjoint_or]
      · have hsym : countPairs (fun u v => S u && R v && G.hasEdge u v) =
                    countPairs (fun u v => R u && S v && G.hasEdge u v) := by
          rw [← countPairs_sym (fun u v => R u && S v && G.hasEdge u v)]
          apply countPairs_congr; intro u v
          rw [G.hasEdge_sym u v]; cases R v <;> cases S u <;> cases G.hasEdge v u <;> rfl
        omega
      · intro u v ⟨h1, h2⟩; simp at h1 h2; exact hRS_disj u ⟨h1.1.1, h2.1.1⟩
    rw [← hRS_eq]
    symm
    unfold countPairs
    rw [sumFinNat_partition rep isRepAll hrepAll_is]
    apply sumFinNat_congr; intro r
    by_cases hwr : W r = true
    · simp only [isRepAll, hwr, ↓reduceIte]
      cases hr : isRep r
      · simp only [Bool.false_eq_true, ↓reduceIte]
      · simp only [↓reduceIte, cutDeg, countPairs]
        apply sumFinNat_congr; intro u
        by_cases hcu : compOf r u = true
        · have hru_eq := (hrep_eq_iff r u hr).mpr hcu
          simp only [hru_eq.2, ↓reduceIte, hcu, Bool.true_and]
          apply countFin_congr; intro v
          by_cases hpos : G.hasEdge u v = true
          · simp only [hpos, Bool.and_true]
            have hpos' : 0 < G.w u v := by simpa [WeightedGraph.hasEdge] using hpos
            cases hcv : compOf r v
            · cases hwv : W v
              · have hrvf : R v = false := by cases h : R v; rfl; exfalso; have h1 := hRW v h; rw [hwv] at h1; cases h1
                have hsvf : S v = false := by simp only [S, hwv, Bool.false_and]
                simp only [hrvf, hsvf, Bool.and_false, Bool.or_self, Bool.false_and]
              · simp only [Bool.true_and, Bool.not_false]
                have hopp := hcomp_cut_opp r u v hr hcu hwv hcv hpos'
                cases hru : R u <;> cases hrv : R v
                · exfalso; exact hopp (hru.trans hrv.symm)
                · simp only [S, hru_eq.1, hru, Bool.not_false, Bool.and_true, Bool.false_and, Bool.false_or]
                · simp only [S, hwv, hrv, Bool.not_false, Bool.and_true, Bool.true_or]
                · exfalso; exact hopp (hru.trans hrv.symm)
            · simp only [Bool.not_true, Bool.and_false]
              have hsame : R u = R v := by rw [hcomp_side r u hr hcu, hcomp_side r v hr hcv]
              cases hru : R u
              · have hrv : R v = false := by rw [← hsame, hru]
                simp only [hrv, Bool.false_and, Bool.and_false, Bool.or_self]
              · have hrv : R v = true := by rw [← hsame, hru]
                have hsv : S v = false := by simp only [S, hrv, Bool.not_true, Bool.and_false]
                have hsu : S u = false := by simp only [S, hru, Bool.not_true, Bool.and_false]
                simp only [hsv, hsu, Bool.and_false, Bool.false_and, Bool.or_self]
          · have hposf := bool_eq_false_of_ne_true hpos
            simp only [hposf, Bool.and_false]
        · have hcuf := bool_eq_false_of_ne_true hcu
          have hrep_ne : rep u ≠ r := fun heq => by
            by_cases hwu : W u = true
            · have h1 := (hrep_eq_iff r u hr).mp ⟨hwu, heq⟩; rw [hcuf] at h1; cases h1
            · have hwuf := bool_eq_false_of_ne_true hwu
              simp only [rep, hwuf, Bool.false_eq_true, ↓reduceDIte] at heq
              subst heq; rw [hwuf] at hwr; cases hwr
          simp only [hrep_ne, ↓reduceIte, hcuf, Bool.false_and, countFin_false]
    · have hwrf := bool_eq_false_of_ne_true hwr
      have hrf : isRep r = false := by simp only [isRep, hwrf, Bool.false_eq_true, false_and, decide_false]
      simp only [isRepAll, hwrf, Bool.false_eq_true, ↓reduceIte, hrf]
      rw [sumFinNat_congr (g := fun _ => 0)]
      · exact sumFinNat_zero n
      · intro u
        by_cases hrep_u : rep u = r
        · have hwuf : W u = false := by
            cases hwu : W u; rfl
            exfalso; have h1 := (hrep_W u hwu).1; rw [hrep_u] at h1; rw [hrf] at h1; cases h1
          have hruf : R u = false := by cases h : R u; rfl; exfalso; have h1 := hRW u h; rw [hwuf] at h1; cases h1
          have hsuf : S u = false := by simp only [S, hwuf, Bool.false_and]
          simp only [hrep_u, ↓reduceIte, hruf, hsuf, Bool.false_and, Bool.or_self, countFin_false]
        · simp only [hrep_u, ↓reduceIte]
  -- 4d. Spanning-tree lower bound per component: `2 * |compOf r| ≤ intEdges r + 2`!
  have hint_ge : ∀ r, isRep r = true → 2 * countFin n (compOf r) ≤ intEdges r + 2 := by
    intro r hr
    have hwr : W r = true := by simp only [isRep, decide_eq_true_eq] at hr; exact hr.1
    apply G.connected_ordered_edges_ge (compOf r)
    · intro u v hu hv
      have hru : G.ReachIn (side r) r u := by simpa [compOf, hwr] using hu
      have hrv : G.ReachIn (side r) r v := by simpa [compOf, hwr] using hv
      -- Convert `ReachIn (side r) u v` into `ReachIn (compOf r) u v`!
      have huv : G.ReachIn (side r) u v := G.ReachIn_trans (G.ReachIn_symm hru) hrv
      have hlift : ∀ x y, G.ReachIn (side r) r x → G.ReachIn (side r) x y → G.ReachIn (compOf r) x y := by
        intro x y hrx hxy
        induction hxy with
        | refl _ => exact ReachIn.refl _ (by simp [compOf, hwr, hrx])
        | @step v0 w0 hxv hsw he ih =>
          have hrw : G.ReachIn (side r) r w0 := ReachIn.step (G.ReachIn_trans hrx hxv) hsw he
          exact ReachIn.step ih (by simp [compOf, hwr, hrw]) he
      exact hlift u v hru huv
    · exact ⟨r, by simp [compOf, hwr, ReachIn.refl r (hside_self r hwr)]⟩
  -- 4e. Final 10-line arithmetic contradiction!
  let k := countFin n isRep
  have hk_eq : 2 * k = sumFinNat n (fun r => if isRep r then 2 else 0) := by
    simp only [k, countFin_eq_sumFinNat, ← sumFinNat_mul]
    apply sumFinNat_congr; intro r; cases isRep r <;> simp
  have hsum_cut_gt : 2 * k < sumFinNat n (fun r => if isRep r then cutDeg r else 0) := by
    rw [hk_eq]
    obtain ⟨r0, hr0, hdeg3⟩ := hex_ge3
    apply sumFinNat_lt
    · intro r
      cases hr : isRep r
      · simp
      · simp only [↓reduceIte]
        exact hdeg_ge2 r hr
    · exact ⟨r0, by simp only [hr0, ↓reduceIte]; omega⟩
  have hsum_cut_ge : 2 * k + 2 ≤ sumFinNat n (fun r => if isRep r then cutDeg r else 0) := by
    omega
  have hsum_int_ge : 2 * countFin n W ≤
      sumFinNat n (fun r => if isRep r then intEdges r else 0) + 2 * k := by
    rw [hV_part, hk_eq, ← sumFinNat_mul, ← sumFinNat_add]
    apply sumFinNat_le; intro r
    cases hr : isRep r
    · simp
    · simp [hint_ge r hr]
  have hE_split : countPairs (fun u v => W u && W v && G.hasEdge u v) =
      sumFinNat n (fun r => if isRep r then intEdges r else 0) +
      sumFinNat n (fun r => if isRep r then cutDeg r else 0) := by
    rw [hE_part, ← sumFinNat_add]
    apply sumFinNat_congr; intro r
    cases isRep r <;> simp
  omega

end MainUnicyclic
end WeightedGraph
end HolographicUnicyclic

/-! ## Section 5: Simple Path Extraction, Lemmas L3 & L4, Exact Integer Extraction Step, and No Non-Superbalanced Saturation -/

namespace HolographicUnicyclic
namespace WeightedGraph

variable {n c : Nat} (G : WeightedGraph n c)

section ExtractionStep
open Classical

/-- Cut-weight symmetry under complementation `Y ↦ !Y`. -/
theorem cutWeight_not (Y : Fin n → Bool) : G.cutWeight (fun u => !Y u) = G.cutWeight Y := by
  unfold cutWeight
  rw [G.edgeSum_sym]
  apply G.edgeSum_congr
  · intro u; simp
  · intro v; rfl

/-- Complement of a minimum `S`-cut is a minimum `(!S)`-cut. -/
theorem isMinCut_not {S : Fin c → Bool} {Y : Fin n → Bool} (hY : G.IsMinCut S Y) :
    G.IsMinCut (fun k => !S k) (fun u => !Y u) := by
  refine ⟨fun u k hbu => by simp [hY.1 u k hbu], fun Z hZ => ?_⟩
  have hZ' : G.Homologous S (fun u => !Z u) := fun u k hbu => by simp [hZ u k hbu]
  rw [G.cutWeight_not Y, ← G.cutWeight_not Z]
  exact hY.2 (fun u => !Z u) hZ'

/-- A simple directed path in `D(W)` stored as a nonempty duplicate-free vertex list `P`. -/
def IsSimpleDirPath (colA colB : Fin c) (W : Fin n → Bool) : List (Fin n) → Prop
  | [] => False
  | [x] => W x = true
  | x :: y :: rest =>
      W x = true ∧ x ∉ (y :: rest) ∧ 0 < G.w x y ∧ G.preord colA colB x y ∧
      IsSimpleDirPath colA colB W (y :: rest)

theorem isSimpleDirPath_mem_W {colA colB : Fin c} {W : Fin n → Bool} :
    ∀ {P : List (Fin n)}, G.IsSimpleDirPath colA colB W P → ∀ u ∈ P, W u = true
  | [], h => False.elim h
  | [x], h => by intro u hu; simp at hu; subst hu; exact h
  | x :: y :: rest, h => by
      intro u hu
      simp at hu
      rcases hu with rfl | hu'
      · exact h.1
      · exact isSimpleDirPath_mem_W h.2.2.2.2 u (by simpa using hu')

theorem isSimpleDirPath_nodup {colA colB : Fin c} {W : Fin n → Bool} :
    ∀ {P : List (Fin n)}, G.IsSimpleDirPath colA colB W P → P.Nodup
  | [], h => False.elim h
  | [x], _ => List.nodup_cons.mpr ⟨by simp, List.nodup_nil⟩
  | x :: y :: rest, h => List.nodup_cons.mpr ⟨h.2.1, isSimpleDirPath_nodup h.2.2.2.2⟩

/-- Strengthened truncation lemma preserving `∀ z ∈ Q, z ∈ P`. -/
theorem truncate_simpleDirPath_mem {colA colB : Fin c} {W : Fin n → Bool} :
    ∀ {P : List (Fin n)}, G.IsSimpleDirPath colA colB W P → ∀ {w : Fin n}, w ∈ P →
      ∃ Q : List (Fin n), G.IsSimpleDirPath colA colB W Q ∧
        Q.head? = P.head? ∧ Q.getLast? = some w ∧ ∀ z ∈ Q, z ∈ P
  | [], hP, _, _ => False.elim hP
  | [x], hP, w, hw => by
      simp at hw; subst hw
      exact ⟨[w], hP, rfl, rfl, fun z hz => hz⟩
  | x :: y :: rest, hP, w, hw => by
      by_cases hwx : w = x
      · subst hwx
        exact ⟨[w], hP.1, rfl, rfl, fun z hz => by simp at hz; subst hz; simp⟩
      · have hw' : w ∈ y :: rest := by
          simp at hw; rcases hw with rfl | h; exact absurd rfl hwx; simpa using h
        obtain ⟨Q, hQ, hQhead, hQlast, hQmem⟩ := truncate_simpleDirPath_mem hP.2.2.2.2 hw'
        cases Q with
        | nil => simp at hQhead
        | cons q0 qrest =>
          simp at hQhead; subst hQhead
          refine ⟨x :: q0 :: qrest, ⟨hP.1, fun hx => hP.2.1 (hQmem x hx), hP.2.2.1, hP.2.2.2.1, hQ⟩,
            rfl, by simpa using hQlast, fun z hz => ?_⟩
          simp at hz
          rcases hz with rfl | hz'
          · simp
          · exact List.mem_cons_of_mem x (hQmem z (by simpa using hz'))

/-- Appending a new vertex `w ∉ P` to the end of a simple directed path preserves simplicity! -/
theorem append_simpleDirPath {colA colB : Fin c} {W : Fin n → Bool} :
    ∀ {P : List (Fin n)}, G.IsSimpleDirPath colA colB W P → ∀ {v w : Fin n},
      P.getLast? = some v → W w = true → w ∉ P →
      0 < G.w v w → G.preord colA colB v w →
      G.IsSimpleDirPath colA colB W (P ++ [w]) ∧ (P ++ [w]).head? = P.head? ∧ (P ++ [w]).getLast? = some w
  | [], hP, _, _, _, _, _, _, _ => False.elim hP
  | [x], hP, v, w, hlast, hw, hnot, he, hp => by
      simp at hlast; subst hlast
      have hne : x ≠ w := fun heq => hnot (by simp [heq])
      exact ⟨⟨hP, by simp [hne], he, hp, hw⟩, rfl, rfl⟩
  | x :: y :: rest, hP, v, w, hlast, hw, hnot, he, hp => by
      have hlast' : (y :: rest).getLast? = some v := by simpa using hlast
      have hnot' : w ∉ y :: rest := fun hm => hnot (List.mem_cons_of_mem x hm)
      have hne_xw : x ≠ w := fun heq => hnot (by simp [heq])
      obtain ⟨hrec, _, hrec_last⟩ := append_simpleDirPath hP.2.2.2.2 hlast' hw hnot' he hp
      have hx_not : x ∉ (y :: rest) ++ [w] := by
        have h1 := hP.2.1
        simp only [List.mem_cons, not_or] at h1
        simp [hne_xw, h1.1, h1.2]
      refine ⟨⟨hP.1, hx_not, hP.2.2.1, hP.2.2.2.1, hrec⟩, rfl, by simpa using hrec_last⟩

/-- Every `DirReach colA colB W a b` extracts a simple directed path `P` from `a` to `b`! -/
theorem dirReach_to_simpleDirPath {colA colB : Fin c} {W : Fin n → Bool} {a b : Fin n}
    (h : G.DirReach colA colB W a b) :
    ∃ P : List (Fin n), G.IsSimpleDirPath colA colB W P ∧ P.head? = some a ∧ P.getLast? = some b := by
  induction h with
  | refl hu => exact ⟨[a], hu, rfl, rfl⟩
  | @step v w hreach hw he hp ih =>
    obtain ⟨P, hP, hhead, hlast⟩ := ih
    by_cases hmem : w ∈ P
    · obtain ⟨Q, hQ, hQh, hQl, _⟩ := G.truncate_simpleDirPath_mem hP hmem
      exact ⟨Q, hQ, hQh.trans hhead, hQl⟩
    · obtain ⟨hP', hPh, hPl⟩ := G.append_simpleDirPath hP hlast hw hmem he hp
      exact ⟨P ++ [w], hP', hPh.trans hhead, hPl⟩

/-- Undirected edge-membership on a path `P`: `true` iff `(u, v)` or `(v, u)` is consecutive in `P`. -/
def onPath : List (Fin n) → Fin n → Fin n → Bool
  | [], _, _ => false
  | [_], _, _ => false
  | x :: y :: rest, u, v =>
      (decide (u = x ∧ v = y) || decide (u = y ∧ v = x)) || onPath (y :: rest) u v

theorem onPath_sym (P : List (Fin n)) (u v : Fin n) : onPath P u v = onPath P v u := by
  induction P with
  | nil => rfl
  | cons x rest ih =>
    cases rest with
    | nil => rfl
    | cons y tail =>
      simp only [onPath, ih]
      by_cases h1 : u = x ∧ v = y <;> by_cases h2 : u = y ∧ v = x
      · obtain ⟨rfl, rfl⟩ := h1; simp
      · obtain ⟨rfl, rfl⟩ := h1; simp
      · obtain ⟨rfl, rfl⟩ := h2; simp
      · have h1' : ¬(v = y ∧ u = x) := fun ⟨a, b⟩ => h1 ⟨b, a⟩
        have h2' : ¬(v = x ∧ u = y) := fun ⟨a, b⟩ => h2 ⟨b, a⟩
        simp [h1, h2, h1', h2']

theorem onPath_self_of_nodup : ∀ {P : List (Fin n)}, P.Nodup → ∀ u, onPath P u u = false
  | [], _, _ => rfl
  | [_], _, _ => rfl
  | x :: y :: rest, hnd, u => by
    have ⟨hxnot, hnd'⟩ := List.nodup_cons.mp hnd
    have hxy : x ≠ y := fun heq => hxnot (by simp [heq])
    simp only [onPath, onPath_self_of_nodup hnd' u, Bool.or_false]
    by_cases h : u = x ∧ u = y
    · exact absurd (h.1.symm.trans h.2) hxy
    · have h' : ¬(u = y ∧ u = x) := fun ⟨a, b⟩ => h ⟨b, a⟩
      simp [h, h']

theorem onPath_pos_weight {colA colB : Fin c} {W : Fin n → Bool} :
    ∀ {P : List (Fin n)}, G.IsSimpleDirPath colA colB W P → ∀ u v, onPath P u v = true → 0 < G.w u v
  | [], h, _, _, hm => False.elim h
  | [_], _, _, _, hm => by simp [onPath] at hm
  | x :: y :: rest, h, u, v, hm => by
    simp only [onPath, Bool.or_eq_true, decide_eq_true_eq] at hm
    rcases hm with (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) | hm'
    · exact h.2.2.1
    · rw [G.w_sym]; exact h.2.2.1
    · exact onPath_pos_weight h.2.2.2.2 u v hm'

/-- Number of edges of `P` crossing a cut `Y` (counted directly along the consecutive pairs of `P`). -/
def pathCrossings (Y : Fin n → Bool) : List (Fin n) → Int
  | [] => 0
  | [_] => 0
  | x :: y :: rest => (if Y x != Y y then 1 else 0) + pathCrossings Y (y :: rest)

theorem pathCrossings_le_length (Y : Fin n → Bool) : ∀ P : List (Fin n), pathCrossings Y P ≤ P.length
  | [] => by simp [pathCrossings]
  | [_] => by simp [pathCrossings]
  | x :: y :: rest => by
    have ih := pathCrossings_le_length Y (y :: rest)
    simp only [pathCrossings, List.length_cons] at *
    cases Y x <;> cases Y y <;> simp <;> omega

theorem pathCrossings_nonneg (Y : Fin n → Bool) : ∀ P : List (Fin n), 0 ≤ pathCrossings Y P
  | [] => by simp [pathCrossings]
  | [_] => by simp [pathCrossings]
  | x :: y :: rest => by
    have ih := pathCrossings_nonneg Y (y :: rest)
    simp only [pathCrossings]
    cases Y x <;> cases Y y <;> simp <;> omega

theorem pathCrossings_not (Y : Fin n → Bool) : ∀ P : List (Fin n),
    pathCrossings (fun u => !Y u) P = pathCrossings Y P
  | [] => rfl
  | [_] => rfl
  | x :: y :: rest => by
    simp only [pathCrossings, pathCrossings_not Y (y :: rest)]
    by_cases hx : Y x = true <;> by_cases hy : Y y = true
    · simp [hx, hy]
    · have hyf := bool_eq_false_of_ne_true hy; simp [hx, hyf]
    · have hxf := bool_eq_false_of_ne_true hx; simp [hxf, hy]
    · have hxf := bool_eq_false_of_ne_true hx; have hyf := bool_eq_false_of_ne_true hy; simp [hxf, hyf]

/-- On any duplicate-free path `P`, the sum over all `(u, v)` with `Y u = true, Y v = false, onPath P u v = true`
    equals `pathCrossings Y P` EXACTLY! -/
theorem sum_onPath_eq_pathCrossings (Y : Fin n → Bool) :
    ∀ {P : List (Fin n)}, P.Nodup →
      sumFin n (fun u => sumFin n (fun v => if Y u && !Y v && onPath P u v then 1 else 0)) =
      pathCrossings Y P
  | [], _ => by
    simp only [onPath, Bool.and_false, Bool.false_eq_true, ↓reduceIte, pathCrossings]
    rw [sumFin_congr (g := fun _ => 0)]
    · exact sumFin_zero n
    · intro u; exact sumFin_zero n
  | [_], _ => by
    simp only [onPath, Bool.and_false, Bool.false_eq_true, ↓reduceIte, pathCrossings]
    rw [sumFin_congr (g := fun _ => 0)]
    · exact sumFin_zero n
    · intro u; exact sumFin_zero n
  | x :: y :: rest, hnd => by
    have ⟨hxnot, hnd'⟩ := List.nodup_cons.mp hnd
    have hxy : x ≠ y := fun heq => hxnot (by simp [heq])
    -- No pair `(x, y)` or `(y, x)` can appear in `onPath (y :: rest)` because `x ∉ y :: rest`!
    have hdisj_xy : ∀ u v, onPath (y :: rest) u v = true → u ≠ x ∧ v ≠ x := by
      have hmem : ∀ {Q : List (Fin n)} {u v : Fin n}, onPath Q u v = true → u ∈ Q ∧ v ∈ Q := by
        intro Q
        induction Q with
        | nil => intro _ _ h; simp [onPath] at h
        | cons a l ih =>
          cases l with
          | nil => intro _ _ h; simp [onPath] at h
          | cons b t =>
            intro u v h
            simp only [onPath, Bool.or_eq_true, decide_eq_true_eq] at h
            rcases h with (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) | h'
            · exact ⟨by simp, by simp⟩
            · exact ⟨by simp, by simp⟩
            · obtain ⟨hu, hv⟩ := ih h'
              exact ⟨List.mem_cons_of_mem a hu, List.mem_cons_of_mem a hv⟩
      intro u v hm
      obtain ⟨hu, hv⟩ := hmem hm
      exact ⟨fun heq => hxnot (heq ▸ hu), fun heq => hxnot (heq ▸ hv)⟩
    have hsplit : ∀ u v,
        (if Y u && !Y v && onPath (x :: y :: rest) u v then (1 : Int) else 0) =
        (if Y u && !Y v && (decide (u = x ∧ v = y) || decide (u = y ∧ v = x)) then 1 else 0) +
        (if Y u && !Y v && onPath (y :: rest) u v then 1 else 0) := by
      intro u v
      simp only [onPath]
      by_cases hrem : onPath (y :: rest) u v = true
      · obtain ⟨hux, hvx⟩ := hdisj_xy u v hrem
        have h1 : ¬(u = x ∧ v = y) := fun ⟨a, _⟩ => hux a
        have h2 : ¬(u = y ∧ v = x) := fun ⟨_, b⟩ => hvx b
        simp [hrem, h1, h2]
      · have hremf := bool_eq_false_of_ne_true hrem
        simp [hremf]
    rw [sumFin_congr (fun u => sumFin_congr (hsplit u))]
    rw [sumFin_congr (fun u => sumFin_add _ _), sumFin_add]
    rw [sum_onPath_eq_pathCrossings Y hnd']
    -- Now evaluate the single-edge term `{(x, y), (y, x)}`!
    have hedge : sumFin n (fun u => sumFin n (fun v =>
        if Y u && !Y v && (decide (u = x ∧ v = y) || decide (u = y ∧ v = x)) then (1 : Int) else 0)) =
        if Y x != Y y then 1 else 0 := by
      have h2split : ∀ u v,
          (if Y u && !Y v && (decide (u = x ∧ v = y) || decide (u = y ∧ v = x)) then (1 : Int) else 0) =
          (if u = x then (if v = y then (if Y x && !Y y then 1 else 0) else 0) else 0) +
          (if u = y then (if v = x then (if Y y && !Y x then 1 else 0) else 0) else 0) := by
        intro u v
        by_cases h1 : u = x ∧ v = y
        · obtain ⟨rfl, rfl⟩ := h1; simp [hxy]
        · by_cases h2 : u = y ∧ v = x
          · obtain ⟨rfl, rfl⟩ := h2; simp [hxy.symm]
          · have h1' : (if u = x then (if v = y then (if Y x && !Y y then (1 : Int) else 0) else 0) else 0) = 0 := by
              by_cases hu : u = x
              · by_cases hv : v = y
                · exact absurd ⟨hu, hv⟩ h1
                · simp [hu, hv]
              · simp [hu]
            have h2' : (if u = y then (if v = x then (if Y y && !Y x then (1 : Int) else 0) else 0) else 0) = 0 := by
              by_cases hu : u = y
              · by_cases hv : v = x
                · exact absurd ⟨hu, hv⟩ h2
                · simp [hu, hv]
              · simp [hu]
            rw [h1', h2']
            simp [h1, h2]
      rw [sumFin_congr (fun u => sumFin_congr (h2split u))]
      rw [sumFin_congr (fun u => sumFin_add _ _), sumFin_add]
      have ha : sumFin n (fun u => sumFin n (fun v => if u = x then (if v = y then (if Y x && !Y y then (1 : Int) else 0) else 0) else 0)) =
          if Y x && !Y y then 1 else 0 := by
        rw [sumFin_congr (g := fun u => if u = x then (if Y x && !Y y then 1 else 0) else 0)]
        · exact sumFin_ite_eq x _
        · intro u
          by_cases hu : u = x
          · simp [hu, sumFin_ite_eq]
          · simp [hu, sumFin_zero]
      have hb : sumFin n (fun u => sumFin n (fun v => if u = y then (if v = x then (if Y y && !Y x then (1 : Int) else 0) else 0) else 0)) =
          if Y y && !Y x then 1 else 0 := by
        rw [sumFin_congr (g := fun u => if u = y then (if Y y && !Y x then 1 else 0) else 0)]
        · exact sumFin_ite_eq y _
        · intro u
          by_cases hu : u = y
          · simp [hu, sumFin_ite_eq]
          · simp [hu, sumFin_zero]
      rw [ha, hb]
      by_cases hx : Y x = true <;> by_cases hy : Y y = true
      · simp [hx, hy]
      · have hyf := bool_eq_false_of_ne_true hy; simp [hx, hyf]
      · have hxf := bool_eq_false_of_ne_true hx; simp [hxf, hy]
      · have hxf := bool_eq_false_of_ne_true hx; have hyf := bool_eq_false_of_ne_true hy; simp [hxf, hyf]
    rw [hedge]
    rfl

/-- LEMMA L3 (Exact 1 Crossing on Every Minimum `AK`-Cut!):
    Along any monotone `true → ... → false` sequence (`Y x_0 = true`, `Y x_last = false`,
    and `Y x_{i+1} = true → Y x_i = true`), `pathCrossings Y P = 1`! -/
theorem pathCrossings_monotone_eq_one (Y : Fin n → Bool) :
    ∀ {P : List (Fin n)} {a b : Fin n},
      P.head? = some a → P.getLast? = some b →
      Y a = true → Y b = false →
      (∀ (Q : List (Fin n)), (∀ x y rest, Q = x :: y :: rest → True) → True) →
      (∀ x y, (∃ p1 p2, P = p1 ++ x :: y :: p2) → Y y = true → Y x = true) →
      pathCrossings Y P = 1 := by
  intro P
  induction P with
  | nil => intro _ _ hh; simp at hh
  | cons x rest ih =>
    cases rest with
    | nil =>
      intro a b hh hl ha hb _ _
      simp at hh hl; subst hh; subst hl; simp [ha] at hb
    | cons y tail =>
      intro a b hh hl ha hb _ hmono
      simp at hh; subst hh
      have hhl : (y :: tail).getLast? = some b := by simpa using hl
      have hmono_xy : Y y = true → Y x = true := hmono x y ⟨[], tail, rfl⟩
      have hmono_tail : ∀ u v, (∃ p1 p2, y :: tail = p1 ++ u :: v :: p2) → Y v = true → Y u = true := by
        intro u v ⟨p1, p2, hp⟩; exact hmono u v ⟨x :: p1, p2, by simp [hp]⟩
      simp only [pathCrossings]
      cases hy : Y y
      · -- `Y x = true, Y y = false`: by monotonicity, EVERY remaining vertex in `y :: tail` has `Y = false`!
        have hall_false : ∀ (Q : List (Fin n)) (u : Fin n), Q.head? = some u → Y u = false →
            (∀ p q, (∃ p1 p2, Q = p1 ++ p :: q :: p2) → Y q = true → Y p = true) →
            pathCrossings Y Q = 0 := by
          intro Q
          induction Q with
          | nil => intro _ _ _ _; rfl
          | cons q0 qt ihq =>
            cases qt with
            | nil => intro _ _ _ _; rfl
            | cons q1 qt' =>
              intro u hq0 hyu hm
              simp at hq0; subst hq0
              have hq1 : Y q1 = false := by
                cases h : Y q1; rfl; exfalso; have := hm q0 q1 ⟨[], qt', rfl⟩ h; simp [hyu] at this
              have hm' : ∀ p q, (∃ p1 p2, q1 :: qt' = p1 ++ p :: q :: p2) → Y q = true → Y p = true := by
                intro p q ⟨p1, p2, hp⟩; exact hm p q ⟨q0 :: p1, p2, by simp [hp]⟩
              simp [pathCrossings, hyu, hq1, ihq q1 rfl hq1 hm']
        have hzero := hall_false (y :: tail) y rfl hy hmono_tail
        simp [ha, hzero]
      · -- `Y x = true, Y y = true`: recurse on `y :: tail`!
        have hrec := ih rfl hhl hy hb (fun _ _ => trivial) hmono_tail
        simp [ha, hrec]

theorem simpleDirPath_adj_preord {colA colB : Fin c} {W : Fin n → Bool} :
    ∀ {P : List (Fin n)}, G.IsSimpleDirPath colA colB W P →
      ∀ x y, (∃ p1 p2, P = p1 ++ x :: y :: p2) → G.preord colA colB x y := by
  intro P hP x y ⟨p1, p2, hp⟩
  induction p1 generalizing P with
  | nil =>
    simp at hp; subst hp
    exact hP.2.2.2.1
  | cons z pz ih =>
    simp at hp; subst hp
    cases pz with
    | nil =>
      simp at hP
      exact ih hP.2.2.2.2 rfl
    | cons z2 pz' =>
      exact ih hP.2.2.2.2 rfl

/-- LEMMA L3 for every separating color region `S` (`S colA ≠ S colB`) and EVERY minimum `S`-cut `Y`! -/
theorem pathCrossings_sep_eq_one {colA colB : Fin c} {W : Fin n → Bool}
    {P : List (Fin n)} {a b : Fin n}
    (hP : G.IsSimpleDirPath colA colB W P)
    (hhead : P.head? = some a) (hlast : P.getLast? = some b)
    (hba : G.bdy a = some colA) (hbb : G.bdy b = some colB)
    {S : Fin c → Bool} {Y : Fin n → Bool}
    (hsep : S colA ≠ S colB) (hY : G.IsMinCut S Y) :
    pathCrossings Y P = 1 := by
  cases hSA : S colA
  · -- `S colA = false, S colB = true`: flip to `!Y`!
    have hSB : S colB = true := by cases h : S colB; exact absurd (hSA.trans h.symm) hsep; rfl
    have hY' := G.isMinCut_not hY
    rw [← pathCrossings_not Y P]
    apply pathCrossings_monotone_eq_one (fun u => !Y u) hhead hlast
    · simp [hY.1 a colA hba, hSA]
    · simp [hY.1 b colB hbb, hSB]
    · intro _ _; trivial
    · intro x y hxy hvy
      have hp := G.simpleDirPath_adj_preord hP x y hxy
      exact hp (fun k => !S k) (fun u => !Y u) (by simp [hSA]) (by simp [hSB]) hY' hvy
  · -- `S colA = true, S colB = false`: direct!
    have hSB : S colB = false := by cases h : S colB; rfl; exact absurd (hSA.trans h.symm) hsep
    apply pathCrossings_monotone_eq_one Y hhead hlast
    · simp [hY.1 a colA hba, hSA]
    · simp [hY.1 b colB hbb, hSB]
    · intro _ _; trivial
    · intro x y hxy hvy
      have hp := G.simpleDirPath_adj_preord hP x y hxy
      exact hp S Y hSA hSB hY hvy

/-- LEMMA L4 for every non-separating color region `S` (`S colA = S colB`) and EVERY minimum `S`-cut `Y`! -/
theorem pathCrossings_nonsep_eq_zero {colA colB : Fin c} {X W : Fin n → Bool}
    {P : List (Fin n)}
    (hX : G.IsMinimalMinCut (regAB colA colB) X)
    (hWX : ∀ u, W u = true → X u = true)
    (hP : G.IsSimpleDirPath colA colB W P)
    {S : Fin c → Bool} {Y : Fin n → Bool}
    (hnonsep : S colA = S colB) (hY : G.IsMinCut S Y) :
    pathCrossings Y P = 0 := by
  have hconst_zero : ∀ (Q : List (Fin n)) (bval : Bool), (∀ u ∈ Q, Y u = bval) → pathCrossings Y Q = 0 := by
    intro Q bval
    induction Q with
    | nil => intro _; rfl
    | cons x rest ih =>
      cases rest with
      | nil => intro _; rfl
      | cons y tail =>
        intro hall
        have hx := hall x (by simp)
        have hy := hall y (by simp)
        have hrec := ih (fun u hu => hall u (List.mem_cons_of_mem x hu))
        simp [pathCrossings, hx, hy, hrec]
  cases hSA : S colA
  · -- `S colA = false, S colB = false`: `X ⊆ !Y`, so every `u ∈ P` has `Y u = false`!
    have hSB : S colB = false := hnonsep.symm.trans hSA
    have hY' := G.isMinCut_not hY
    have hsub := G.entanglement_wedge_nesting
      (S₁ := regAB colA colB) (S₂ := fun k => !S k)
      (fun k hk => by simp [regAB] at hk; rcases hk with rfl | rfl <;> simp [hSA, hSB])
      hX hY'
    apply hconst_zero P false
    intro u hu
    have hny := hsub u (hWX u (G.isSimpleDirPath_mem_W hP u hu))
    simpa using hny
  · -- `S colA = true, S colB = true`: `X ⊆ Y`, so every `u ∈ P` has `Y u = true`!
    have hSB : S colB = true := hnonsep.symm.trans hSA
    have hsub := G.entanglement_wedge_nesting
      (S₁ := regAB colA colB) (S₂ := S)
      (fun k hk => by simp [regAB] at hk; rcases hk with rfl | rfl <;> simp [hSA, hSB])
      hX hY
    apply hconst_zero P true
    intro u hu
    exact hsub u (hWX u (G.isSimpleDirPath_mem_W hP u hu))

/-- Construct the scaled-and-decremented graph `G' = M * G - 1_P` (positive weights on all edges!). -/
def decrementPath {colA colB : Fin c} {W : Fin n → Bool} (P : List (Fin n))
    (hP : G.IsSimpleDirPath colA colB W P) : WeightedGraph n c where
  w u v := ((P.length : Int) + 1) * G.w u v - if onPath P u v then 1 else 0
  w_sym u v := by rw [G.w_sym u v, onPath_sym P u v]
  w_self u := by rw [G.w_self u, onPath_self_of_nodup (G.isSimpleDirPath_nodup hP) u]; simp
  w_nonneg u v := by
    have hw := G.w_nonneg u v
    cases hon : onPath P u v
    · simp; exact Int.mul_nonneg (by omega) hw
    · have hpos := G.onPath_pos_weight hP u v hon
      have hmul : ((P.length : Int) + 1) * 1 ≤ ((P.length : Int) + 1) * G.w u v :=
        Int.mul_le_mul_of_nonneg_left hpos (by omega)
      simp; omega
  bdy := G.bdy

/-- Exact cut weight of `decrementPath G P`: `c_{G'}(Y) = (|P| + 1) * c_G(Y) - pathCrossings Y P`! -/
theorem cutWeight_decrementPath {colA colB : Fin c} {W : Fin n → Bool}
    (P : List (Fin n)) (hP : G.IsSimpleDirPath colA colB W P) (Y : Fin n → Bool) :
    (G.decrementPath P hP).cutWeight Y =
    ((P.length : Int) + 1) * G.cutWeight Y - pathCrossings Y P := by
  rw [← sum_onPath_eq_pathCrossings Y (G.isSimpleDirPath_nodup hP)]
  unfold cutWeight edgeSum decrementPath
  simp only
  rw [← sumFin_mul, ← sumFin_sub]
  apply sumFin_congr; intro u
  rw [← sumFin_mul, ← sumFin_sub]
  apply sumFin_congr; intro v
  by_cases hyu : Y u = true <;> by_cases hyv : Y v = true <;> by_cases hon : onPath P u v = true
  · simp [hyu, hyv, hon]
  · have honf := bool_eq_false_of_ne_true hon; simp [hyu, hyv, honf]
  · have hyvf := bool_eq_false_of_ne_true hyv; simp [hyu, hyvf, hon]
  · have hyvf := bool_eq_false_of_ne_true hyv; have honf := bool_eq_false_of_ne_true hon; simp [hyu, hyvf, honf]
  · have hyuf := bool_eq_false_of_ne_true hyu; simp [hyuf, hyv, hon]
  · have hyuf := bool_eq_false_of_ne_true hyu; have honf := bool_eq_false_of_ne_true hon; simp [hyuf, hyv, honf]
  · have hyuf := bool_eq_false_of_ne_true hyu; have hyvf := bool_eq_false_of_ne_true hyv; simp [hyuf, hyvf, hon]
  · have hyuf := bool_eq_false_of_ne_true hyu; have hyvf := bool_eq_false_of_ne_true hyv; have honf := bool_eq_false_of_ne_true hon; simp [hyuf, hyvf, honf]

/-- Bell pair entropy vector `b_{AB}(S) = 1` iff `S colA ≠ S colB`, else `0`. -/
def bellVec (colA colB : Fin c) (S : Fin c → Bool) : Int :=
  if S colA ≠ S colB then 1 else 0

/-- EXACT INTEGER BELL-EXTRACTION IDENTITY:
    With `G' = (|P| + 1) * G - 1_P`, EVERY minimum `S`-cut `Y` of `G` remains a minimum `S`-cut of `G'`,
    and its cut weight satisfies:
      `cutWeight G' Y + bellVec colA colB S = (|P| + 1) * cutWeight G Y`! -/
theorem exact_integer_extraction_step {colA colB : Fin c} {X W : Fin n → Bool}
    {P : List (Fin n)} {a b : Fin n}
    (hX : G.IsMinimalMinCut (regAB colA colB) X)
    (hWX : ∀ u, W u = true → X u = true)
    (hP : G.IsSimpleDirPath colA colB W P)
    (hhead : P.head? = some a) (hlast : P.getLast? = some b)
    (hba : G.bdy a = some colA) (hbb : G.bdy b = some colB)
    {S : Fin c → Bool} {Y : Fin n → Bool} (hY : G.IsMinCut S Y) :
    (G.decrementPath P hP).IsMinCut S Y ∧
    (G.decrementPath P hP).cutWeight Y + bellVec colA colB S =
      ((P.length : Int) + 1) * G.cutWeight Y := by
  have hcrossY : pathCrossings Y P = bellVec colA colB S := by
    unfold bellVec
    split
    · next hsep => exact G.pathCrossings_sep_eq_one hP hhead hlast hba hbb hsep hY
    · next hnot =>
      have hnonsep : S colA = S colB := Classical.byContradiction hnot
      exact G.pathCrossings_nonsep_eq_zero hX hWX hP hnonsep hY
  have heqY : (G.decrementPath P hP).cutWeight Y + bellVec colA colB S = ((P.length : Int) + 1) * G.cutWeight Y := by
    rw [G.cutWeight_decrementPath P hP Y, hcrossY]; omega
  refine ⟨⟨hY.1, fun Z hZ => ?_⟩, heqY⟩
  rw [G.cutWeight_decrementPath P hP Y, G.cutWeight_decrementPath P hP Z, hcrossY]
  have hle : G.cutWeight Y ≤ G.cutWeight Z := hY.2 Z hZ
  by_cases heqZ : G.cutWeight Z = G.cutWeight Y
  · have hZmin : G.IsMinCut S Z := ⟨hZ, fun U hU => by rw [heqZ]; exact hY.2 U hU⟩
    have hcrossZ : pathCrossings Z P = bellVec colA colB S := by
      unfold bellVec
      split
      · next hsep => exact G.pathCrossings_sep_eq_one hP hhead hlast hba hbb hsep hZmin
      · next hnot =>
        have hnonsep : S colA = S colB := Classical.byContradiction hnot
        exact G.pathCrossings_nonsep_eq_zero hX hWX hP hnonsep hZmin
    rw [heqZ, hcrossZ]; omega
  · have hstrict : G.cutWeight Y + 1 ≤ G.cutWeight Z := by omega
    have hmul : ((P.length : Int) + 1) * (G.cutWeight Y + 1) ≤ ((P.length : Int) + 1) * G.cutWeight Z :=
      Int.mul_le_mul_of_nonneg_left hstrict (by omega)
    have hcross_le := pathCrossings_le_length Z P
    have hbell_ge : 0 ≤ bellVec colA colB S := by unfold bellVec; split <;> omega
    have hdist : ((P.length : Int) + 1) * (G.cutWeight Y + 1) =
                 ((P.length : Int) + 1) * G.cutWeight Y + ((P.length : Int) + 1) := by
      rw [Int.mul_add, Int.mul_one]
    omega

/-- Existence of a minimum `S`-cut for every finite `WeightedGraph n c` and every region `S`. -/
theorem exists_minCut (S : Fin c → Bool) : ∃ Y : Fin n → Bool, G.IsMinCut S Y := by
  -- Every `S`-homologous cut has non-negative `cutWeight`, so a minimum exists by `Nat.find` / strong induction!
  let Y0 : Fin n → Bool := fun u => match G.bdy u with | some k => S k | none => false
  have hY0 : G.Homologous S Y0 := fun u k hbu => by simp [Y0, hbu]
  have hnn : ∀ Z, 0 ≤ G.cutWeight Z := fun Z => G.edgeSum_nonneg Z (fun v => !Z v)
  suffices h : ∀ (k : Nat) (Y : Fin n → Bool), G.Homologous S Y → G.cutWeight Y = (k : Int) →
      ∃ Ym, G.IsMinCut S Ym by
    have hk0 : 0 ≤ G.cutWeight Y0 := hnn Y0
    exact h (G.cutWeight Y0).toNat Y0 hY0 (by omega)
  intro k
  induction k using Nat.strongRecOn with
  | ind k ih =>
    intro Y hY hwk
    by_cases hmin : ∀ Z, G.Homologous S Z → G.cutWeight Y ≤ G.cutWeight Z
    · exact ⟨Y, hY, hmin⟩
    · have hex : ∃ Z, G.Homologous S Z ∧ G.cutWeight Z < G.cutWeight Y :=
        Classical.byContradiction fun hno =>
          hmin (fun Z hZ => Classical.byContradiction fun hlt => hno ⟨Z, hZ, by omega⟩)
      obtain ⟨Z, hZ, hlt⟩ := hex
      have hnnZ := hnn Z
      exact ih (G.cutWeight Z).toNat (by omega) Z hZ (by omega)

/-- Entropy function `G.entropy S : Int` = cut weight of any minimum `S`-cut of `G`. -/
noncomputable def entropy (S : Fin c → Bool) : Int :=
  G.cutWeight (Classical.choose (G.exists_minCut S))

theorem entropy_eq_of_isMinCut {S : Fin c → Bool} {Y : Fin n → Bool} (hY : G.IsMinCut S Y) :
    G.entropy S = G.cutWeight Y := by
  have hspec := Classical.choose_spec (G.exists_minCut S)
  have h1 := hspec.2 Y hY.1
  have h2 := hY.2 _ hspec.1
  unfold entropy; omega

/-- Evaluate a linear entropy inequality `ineq : List (Int × (Fin c → Bool))` on an entropy vector `s`. -/
def evalIneq (ineq : List (Int × (Fin c → Bool))) (s : (Fin c → Bool) → Int) : Int :=
  ineq.foldr (fun (coeff, S) acc => coeff * s S + acc) 0

theorem evalIneq_add (ineq : List (Int × (Fin c → Bool))) (s₁ s₂ : (Fin c → Bool) → Int) :
    evalIneq ineq (fun S => s₁ S + s₂ S) = evalIneq ineq s₁ + evalIneq ineq s₂ := by
  induction ineq with
  | nil => rfl
  | cons hd tl ih =>
    simp only [evalIneq, List.foldr_cons] at *
    rw [ih, Int.mul_add]
    omega

theorem evalIneq_mul (ineq : List (Int × (Fin c → Bool))) (M : Int) (s : (Fin c → Bool) → Int) :
    evalIneq ineq (fun S => M * s S) = M * evalIneq ineq s := by
  induction ineq with
  | nil => simp [evalIneq]
  | cons hd tl ih =>
    simp only [evalIneq, List.foldr_cons] at *
    rw [ih, Int.mul_add]
    have hassoc : hd.1 * (M * s hd.2) = M * (hd.1 * s hd.2) := by
      rw [← Int.mul_assoc, Int.mul_comm hd.1 M, Int.mul_assoc]
    rw [hassoc]

theorem evalIneq_zero (ineq : List (Int × (Fin c → Bool))) :
    evalIneq ineq (fun _ => 0) = 0 := by
  induction ineq with
  | nil => rfl
  | cons hd tl ih => simp [evalIneq] at *; exact ih

/-- GRAND UNIVERSAL COROLLARY (Sharp Circuit-Rank Threshold `b₁(E_min(AB)) ≥ 2` for ALL `N ≥ 2`!):
    Let `ineq` be ANY holographic entropy inequality valid on all `n`-vertex `c`-color graphs
    (`∀ H : WeightedGraph n c, 0 ≤ evalIneq ineq H.entropy`) that is NON-SUPERBALANCED on `(colA, colB)`
    (`0 < evalIneq ineq (bellVec colA colB)`).
    If `G` has an inclusion-minimal minimum `AB`-cut `X` with an `(A, B)`-bridging connected component
    `W ⊆ X` of circuit rank `b₁(W) ≤ 1` (`2|E(W)| ≤ 2|V(W)|`), then
      `0 < evalIneq ineq G.entropy`
    — i.e., `G` CANNOT saturate ANY non-superbalanced holographic entropy inequality! -/
theorem unicyclic_ew_cannot_saturate_non_superbalanced
    {colA colB : Fin c} {X W : Fin n → Bool}
    (hX : G.IsMinimalMinCut (regAB colA colB) X)
    (hWX : ∀ u, W u = true → X u = true)
    (hW_iso : ∀ u v, W u = true → X v = true → W v = false → G.w u v = 0)
    (hW_conn : ∀ u v, W u = true → W v = true → G.ReachIn W u v)
    (hW_A : ∃ a, W a = true ∧ G.bdy a = some colA)
    (hW_B : ∃ b, W b = true ∧ G.bdy b = some colB)
    (hUnicyclic : countPairs (fun u v => W u && W v && G.hasEdge u v) ≤ 2 * countFin n W)
    (ineq : List (Int × (Fin c → Bool)))
    (hValid : ∀ H : WeightedGraph n c, 0 ≤ evalIneq ineq H.entropy)
    (hNSB : 0 < evalIneq ineq (bellVec colA colB)) :
    0 < evalIneq ineq G.entropy := by
  by_cases hAB : colA = colB
  · subst hAB
    exfalso
    have h0 : bellVec colA colA = fun _ => 0 := by funext S; simp [bellVec]
    rw [h0, evalIneq_zero] at hNSB
    omega
  · obtain ⟨a, b, _, hba, _, hbb, hreach⟩ :=
      G.unicyclic_ew_exists_dirReach hX hWX hW_iso hW_conn hW_A hW_B hUnicyclic
    obtain ⟨P, hP, hhead, hlast⟩ := G.dirReach_to_simpleDirPath hreach
    let G' := G.decrementPath P hP
    let M : Int := (P.length : Int) + 1
    have hent_eq : (fun S => G'.entropy S + bellVec colA colB S) = (fun S => M * G.entropy S) := by
      funext S
      obtain ⟨Y, hY⟩ := G.exists_minCut S
      obtain ⟨hY', hstep⟩ := G.exact_integer_extraction_step hX hWX hP hhead hlast hba hbb hY
      rw [G.entropy_eq_of_isMinCut hY, G'.entropy_eq_of_isMinCut hY']
      exact hstep
    have hpair : evalIneq ineq G'.entropy + evalIneq ineq (bellVec colA colB) = M * evalIneq ineq G.entropy := by
      rw [← evalIneq_add, hent_eq, evalIneq_mul]
    have hG'_nonneg := hValid G'
    have hM_pos : 0 < M := by omega
    have hprod_pos : 0 < M * evalIneq ineq G.entropy := by omega
    exact Classical.byContradiction fun hle => by
      have hv_le : evalIneq ineq G.entropy ≤ 0 := by omega
      have hmul_le : M * evalIneq ineq G.entropy ≤ M * 0 := Int.mul_le_mul_of_nonneg_left hv_le (by omega)
      simp at hmul_le
      omega

end ExtractionStep
end WeightedGraph
end HolographicUnicyclic

#print axioms HolographicUnicyclic.WeightedGraph.unicyclic_ew_exists_dirReach
#print axioms HolographicUnicyclic.WeightedGraph.exact_integer_extraction_step
#print axioms HolographicUnicyclic.WeightedGraph.unicyclic_ew_cannot_saturate_non_superbalanced


/-! ## Section 13: Sharp Global Converse at `b₁ = 2` Inside Pure Unit-Weight Cactus Graphs

We formally prove that the universal unicyclic threshold `b₁(W) ≤ 1` is **globally sharp** even
within **unit-weight, zero-splitter, pure cactus graphs** (planar, outerplanar, series-parallel,
treewidth 2, no shared cycle edges, no `K₄ - e`, `K₄`, or `K₂,₃` minor):

1. `contraction5_sound`: General binary contraction-map soundness theorem (for ALL vertex counts `n`,
   ALL `H : WeightedGraph n c`, proved from Hamming-1 edges via the 5-step triangle inequality).
2. `packing_le_entropy`: General weak max-flow / min-cut duality theorem (any list of edge-disjoint
   `S`-to-`Sᶜ` paths in a unit-or-greater edge-weight graph lower-bounds `G.entropy S`).
3. `cactusC66`: The 32-vertex pure-leaf `WeightedGraph 32 10` (`11` bulk vertices `0..10` forming
   two unit-weight 6-cycles `0-1-2-3-4-5-0` and `0-6-7-8-9-10-0` glued at hub `0`, plus `21`
   degree-1 external boundary leaves `11..31`: `11..21` colored `A`/`B` and `22..31` colored
   `C..J`). Full graph has `|V| = 32`, `|E| = 33`, `b₁(cactusC66) = 2`, every boundary vertex
   has degree `1`, and its unique inclusion-minimal minimum `AB`-cut `cactusEminAB` (`0..21`)
   satisfies `b₁(E_min(AB)) = 2` (matching Theorem 1's exact `IsMinimalMinCut` and `countPairs`
   predicates with `b₁ = 2` instead of `b₁ ≤ 1`!).
4. `cactusIneq_valid`: For EVERY `n : Nat` and EVERY `H : WeightedGraph n 10`,
     `0 ≤ evalIneq cactusIneq H.entropy`
   (certified in Lean's kernel via an explicit `32 × 44` binary contraction table, ZERO `native_decide`!).
5. `cactusIneq_non_superbalanced`: `evalIneq cactusIneq (bellVec colA colB) = 4 > 0`.
6. `cactusC66_saturates_cactusIneq`: `evalIneq cactusIneq cactusC66.entropy = 0`
   (exact upper bounds from 5 witness cuts + exact lower bounds from 27 edge-disjoint path packings).
7. `cactusC66_IAB_pos`: `1 ≤ I_{cactusC66}(A : B)`.
8. `cactusC66_globally_non_bell_extractable`: NO positive conic combination of `b_AB` and ANY finite
   collection of holographic graphs of ANY sizes `n_k` can realize `cactusC66.entropy`.
-/

namespace CactusGlobalNBE

open HolographicUnicyclic
open HolographicUnicyclic.WeightedGraph

/-! ### 13.1 Symmetric Cut-Weight Identity -/

theorem two_mul_cutWeight_eq_symm_sum {n c : Nat} (G : WeightedGraph n c) (Y : Fin n → Bool) :
    2 * G.cutWeight Y =
      sumFin n (fun u => sumFin n (fun v => if Y u != Y v then G.w u v else 0)) := by
  have h1 : G.cutWeight Y = G.edgeSum Y (fun v => !Y v) := rfl
  have h2 : G.edgeSum Y (fun v => !Y v) = G.edgeSum (fun v => !Y v) Y := G.edgeSum_sym Y (fun v => !Y v)
  have hadd : 2 * G.cutWeight Y = G.edgeSum Y (fun v => !Y v) + G.edgeSum (fun v => !Y v) Y := by omega
  rw [hadd]
  unfold WeightedGraph.edgeSum
  rw [← sumFin_add]
  apply sumFin_congr; intro u
  rw [← sumFin_add]
  apply sumFin_congr; intro v
  cases hYu : Y u <;> cases hYv : Y v <;> simp [hYu, hYv]

/-! ### 13.2 General 5-Bit Binary Contraction-Map Soundness Theorem -/

def bitVal (b : Bool) (k : Nat) : Nat := if b then k else 0

def toBit5Nat (b0 b1 b2 b3 b4 : Bool) : Nat :=
  bitVal b0 1 + bitVal b1 2 + bitVal b2 4 + bitVal b3 8 + bitVal b4 16

theorem toBit5Nat_lt (b0 b1 b2 b3 b4 : Bool) : toBit5Nat b0 b1 b2 b3 b4 < 32 := by
  cases b0 <;> cases b1 <;> cases b2 <;> cases b3 <;> cases b4 <;> decide

def toBit5 (b : Fin 5 → Bool) : Fin 32 :=
  ⟨toBit5Nat (b ⟨0, by omega⟩) (b ⟨1, by omega⟩) (b ⟨2, by omega⟩) (b ⟨3, by omega⟩) (b ⟨4, by omega⟩),
   toBit5Nat_lt _ _ _ _ _⟩

def fromBit5 (x : Fin 32) (i : Fin 5) : Bool :=
  ((x.val >>> i.val) &&& 1) == 1

theorem fromBit5_toBit5Nat (b0 b1 b2 b3 b4 : Bool) :
    ((toBit5Nat b0 b1 b2 b3 b4 >>> 0) &&& 1 == 1) = b0 ∧
    ((toBit5Nat b0 b1 b2 b3 b4 >>> 1) &&& 1 == 1) = b1 ∧
    ((toBit5Nat b0 b1 b2 b3 b4 >>> 2) &&& 1 == 1) = b2 ∧
    ((toBit5Nat b0 b1 b2 b3 b4 >>> 3) &&& 1 == 1) = b3 ∧
    ((toBit5Nat b0 b1 b2 b3 b4 >>> 4) &&& 1 == 1) = b4 := by
  cases b0 <;> cases b1 <;> cases b2 <;> cases b3 <;> cases b4 <;> decide

theorem fromBit5_toBit5 (b : Fin 5 → Bool) (i : Fin 5) :
    fromBit5 (toBit5 b) i = b i := by
  have h := fromBit5_toBit5Nat (b ⟨0, by omega⟩) (b ⟨1, by omega⟩) (b ⟨2, by omega⟩) (b ⟨3, by omega⟩) (b ⟨4, by omega⟩)
  match i with
  | ⟨0, _⟩ => exact h.1
  | ⟨1, _⟩ => exact h.2.1
  | ⟨2, _⟩ => exact h.2.2.1
  | ⟨3, _⟩ => exact h.2.2.2.1
  | ⟨4, _⟩ => exact h.2.2.2.2

def flipBit5 (x : Fin 32) (i : Fin 5) : Fin 32 :=
  toBit5 (fun j => if j = i then !fromBit5 x j else fromBit5 x j)

theorem toBit5_fromBit5 (x : Fin 32) : toBit5 (fromBit5 x) = x := by
  have h : ∀ k : Fin 32, toBit5 (fromBit5 k) = k := by decide
  exact h x

def hamDist5 (alpha : Fin 5 → Int) (x y : Fin 32) : Int :=
  sumFin 5 (fun i => if fromBit5 x i != fromBit5 y i then alpha i else 0)

def binDist (M : Nat) (u v : Fin M → Bool) : Int :=
  sumFin M (fun k => if u k != v k then 1 else 0)

theorem binDist_self (M : Nat) (u : Fin M → Bool) : binDist M u u = 0 := by
  unfold binDist
  rw [sumFin_congr (g := fun _ => 0)]
  · exact sumFin_zero M
  · intro k; cases u k <;> rfl

theorem binDist_triangle (M : Nat) (u v w : Fin M → Bool) :
    binDist M u w ≤ binDist M u v + binDist M v w := by
  unfold binDist
  rw [← sumFin_add]
  apply sumFin_le; intro k
  cases u k <;> cases v k <;> cases w k <;> simp

theorem setBit_step {M : Nat} (f : Fin 32 → Fin M → Bool) (alpha : Fin 5 → Int)
    (hH1 : ∀ (x : Fin 32) (i : Fin 5), binDist M (f x) (f (flipBit5 x i)) ≤ alpha i)
    (a b : Fin 5 → Bool) (k : Fin 5)
    (hdiff : ∀ j, j ≠ k → a j = b j) :
    binDist M (f (toBit5 a)) (f (toBit5 b)) ≤ (if a k != b k then alpha k else 0) := by
  by_cases heq : a k = b k
  · have hab : a = b := by
      funext j
      by_cases hjk : j = k
      · subst hjk; exact heq
      · exact hdiff j hjk
    subst hab
    rw [binDist_self]
    simp
  · have hflip : toBit5 b = flipBit5 (toBit5 a) k := by
      unfold flipBit5
      congr 1
      funext j
      rw [fromBit5_toBit5]
      by_cases hjk : j = k
      · subst hjk
        simp
        cases ha : a j <;> cases hb : b j <;> simp_all
      · simp [hjk, hdiff j hjk]
    rw [hflip]
    have hne : (a k != b k) = true := by
      cases ha : a k <;> cases hb : b k <;> simp_all
    simp [hne]
    exact hH1 (toBit5 a) k

theorem hamming1_implies_all_pairs {M : Nat} (f : Fin 32 → Fin M → Bool) (alpha : Fin 5 → Int)
    (hH1 : ∀ (x : Fin 32) (i : Fin 5), binDist M (f x) (f (flipBit5 x i)) ≤ alpha i)
    (x y : Fin 32) :
    binDist M (f x) (f y) ≤ hamDist5 alpha x y := by
  let a := fromBit5 x
  let b := fromBit5 y
  let z0 : Fin 5 → Bool := a
  let z1 : Fin 5 → Bool := fun j => if j.val < 1 then b j else a j
  let z2 : Fin 5 → Bool := fun j => if j.val < 2 then b j else a j
  let z3 : Fin 5 → Bool := fun j => if j.val < 3 then b j else a j
  let z4 : Fin 5 → Bool := fun j => if j.val < 4 then b j else a j
  let z5 : Fin 5 → Bool := b
  have s0 : binDist M (f x) (f (toBit5 z1)) ≤ (if a ⟨0, by omega⟩ != b ⟨0, by omega⟩ then alpha ⟨0, by omega⟩ else 0) := by
    have h := setBit_step f alpha hH1 z0 z1 ⟨0, by omega⟩ (fun j hj => by
      have hne : j.val ≠ 0 := fun h0 => hj (Fin.ext h0)
      have hlt : ¬ j.val < 1 := by omega
      simp only [z0, z1, hlt, ↓reduceIte])
    have hx : toBit5 z0 = x := toBit5_fromBit5 x
    rw [hx] at h
    simpa only [z0, z1, show (0 : Nat) < 1 by omega, ↓reduceIte] using h
  have s1 : binDist M (f (toBit5 z1)) (f (toBit5 z2)) ≤ (if a ⟨1, by omega⟩ != b ⟨1, by omega⟩ then alpha ⟨1, by omega⟩ else 0) := by
    have h := setBit_step f alpha hH1 z1 z2 ⟨1, by omega⟩ (fun j hj => by
      have hne : j.val ≠ 1 := fun h1 => hj (Fin.ext h1)
      by_cases h0 : j.val < 1
      · have h2 : j.val < 2 := by omega
        simp only [z1, z2, h0, h2, ↓reduceIte]
      · have h2 : ¬ j.val < 2 := by omega
        simp only [z1, z2, h0, h2, ↓reduceIte])
    simpa only [z1, z2, show ¬ (1 : Nat) < 1 by omega, show (1 : Nat) < 2 by omega, ↓reduceIte] using h
  have s2 : binDist M (f (toBit5 z2)) (f (toBit5 z3)) ≤ (if a ⟨2, by omega⟩ != b ⟨2, by omega⟩ then alpha ⟨2, by omega⟩ else 0) := by
    have h := setBit_step f alpha hH1 z2 z3 ⟨2, by omega⟩ (fun j hj => by
      have hne : j.val ≠ 2 := fun h2 => hj (Fin.ext h2)
      by_cases h0 : j.val < 2
      · have h3 : j.val < 3 := by omega
        simp only [z2, z3, h0, h3, ↓reduceIte]
      · have h3 : ¬ j.val < 3 := by omega
        simp only [z2, z3, h0, h3, ↓reduceIte])
    simpa only [z2, z3, show ¬ (2 : Nat) < 2 by omega, show (2 : Nat) < 3 by omega, ↓reduceIte] using h
  have s3 : binDist M (f (toBit5 z3)) (f (toBit5 z4)) ≤ (if a ⟨3, by omega⟩ != b ⟨3, by omega⟩ then alpha ⟨3, by omega⟩ else 0) := by
    have h := setBit_step f alpha hH1 z3 z4 ⟨3, by omega⟩ (fun j hj => by
      have hne : j.val ≠ 3 := fun h3 => hj (Fin.ext h3)
      by_cases h0 : j.val < 3
      · have h4 : j.val < 4 := by omega
        simp only [z3, z4, h0, h4, ↓reduceIte]
      · have h4 : ¬ j.val < 4 := by omega
        simp only [z3, z4, h0, h4, ↓reduceIte])
    simpa only [z3, z4, show ¬ (3 : Nat) < 3 by omega, show (3 : Nat) < 4 by omega, ↓reduceIte] using h
  have s4 : binDist M (f (toBit5 z4)) (f y) ≤ (if a ⟨4, by omega⟩ != b ⟨4, by omega⟩ then alpha ⟨4, by omega⟩ else 0) := by
    have h := setBit_step f alpha hH1 z4 z5 ⟨4, by omega⟩ (fun j hj => by
      have hlt : j.val < 4 := by have := j.isLt; have : j.val ≠ 4 := fun h4 => hj (Fin.ext h4); omega
      simp only [z4, z5, hlt, ↓reduceIte])
    have hy : toBit5 z5 = y := toBit5_fromBit5 y
    rw [hy] at h
    simpa only [z4, z5, show ¬ (4 : Nat) < 4 by omega, ↓reduceIte] using h
  have ht1 := binDist_triangle M (f x) (f (toBit5 z1)) (f y)
  have ht2 := binDist_triangle M (f (toBit5 z1)) (f (toBit5 z2)) (f y)
  have ht3 := binDist_triangle M (f (toBit5 z2)) (f (toBit5 z3)) (f y)
  have ht4 := binDist_triangle M (f (toBit5 z3)) (f (toBit5 z4)) (f y)
  have hsum5 : ∀ (g : Fin 5 → Int),
      sumFin 5 g = g ⟨0, by omega⟩ + g ⟨1, by omega⟩ + g ⟨2, by omega⟩ + g ⟨3, by omega⟩ + g ⟨4, by omega⟩ := by
    intro g
    have h0 : sumFin 5 g = 0 + g ⟨0, by omega⟩ + g ⟨1, by omega⟩ + g ⟨2, by omega⟩ + g ⟨3, by omega⟩ + g ⟨4, by omega⟩ := rfl
    omega
  have hsum : hamDist5 alpha x y =
      (if a ⟨0, by omega⟩ != b ⟨0, by omega⟩ then alpha ⟨0, by omega⟩ else 0) +
      (if a ⟨1, by omega⟩ != b ⟨1, by omega⟩ then alpha ⟨1, by omega⟩ else 0) +
      (if a ⟨2, by omega⟩ != b ⟨2, by omega⟩ then alpha ⟨2, by omega⟩ else 0) +
      (if a ⟨3, by omega⟩ != b ⟨3, by omega⟩ then alpha ⟨3, by omega⟩ else 0) +
      (if a ⟨4, by omega⟩ != b ⟨4, by omega⟩ then alpha ⟨4, by omega⟩ else 0) :=
    hsum5 (fun i => if a i != b i then alpha i else 0)
  omega

/-- General 5-LHS Binary Contraction-Map Soundness Theorem:
    Valid for EVERY finite vertex count `n` and EVERY `H : WeightedGraph n c`! -/
theorem contraction5_sound {c M : Nat}
    (alpha : Fin 5 → Int)
    (lhsReg : Fin 5 → Fin c → Bool)
    (rhsReg : Fin M → Fin c → Bool)
    (f : Fin 32 → Fin M → Bool)
    (hBdy : ∀ (col : Fin c) (k : Fin M), f (toBit5 (fun i => lhsReg i col)) k = rhsReg k col)
    (hH1 : ∀ (x : Fin 32) (i : Fin 5), binDist M (f x) (f (flipBit5 x i)) ≤ alpha i)
    {n : Nat} (H : WeightedGraph n c) :
    sumFin M (fun k => H.entropy (rhsReg k)) ≤
    sumFin 5 (fun i => alpha i * H.entropy (lhsReg i)) := by
  let Y : Fin 5 → Fin n → Bool := fun i => Classical.choose (H.exists_minCut (lhsReg i))
  have hY : ∀ i, H.IsMinCut (lhsReg i) (Y i) := fun i => Classical.choose_spec (H.exists_minCut (lhsReg i))
  let phi : Fin n → Fin 32 := fun u => toBit5 (fun i => Y i u)
  let Z : Fin M → Fin n → Bool := fun k u => f (phi u) k
  have hZ_hom : ∀ k, H.Homologous (rhsReg k) (Z k) := by
    intro k u col hb
    have hphi : phi u = toBit5 (fun i => lhsReg i col) := by
      unfold phi
      congr 1
      funext i
      exact (hY i).1 u col hb
    show f (phi u) k = rhsReg k col
    rw [hphi]
    exact hBdy col k
  have hZ_le : ∀ k, H.entropy (rhsReg k) ≤ H.cutWeight (Z k) := by
    intro k
    have hspec := Classical.choose_spec (H.exists_minCut (rhsReg k))
    exact hspec.2 (Z k) (hZ_hom k)
  have hsum_le : sumFin M (fun k => H.entropy (rhsReg k)) ≤ sumFin M (fun k => H.cutWeight (Z k)) :=
    sumFin_le hZ_le
  -- Multiply by 2 and compare via pairwise contraction!
  have h2R : 2 * sumFin M (fun k => H.cutWeight (Z k)) =
      sumFin n (fun u => sumFin n (fun v => H.w u v * binDist M (f (phi u)) (f (phi v)))) := by
    rw [← sumFin_mul]
    rw [sumFin_congr (fun k => two_mul_cutWeight_eq_symm_sum H (Z k))]
    rw [sumFin_comm]
    apply sumFin_congr; intro u
    rw [sumFin_comm]
    apply sumFin_congr; intro v
    unfold binDist
    rw [← sumFin_mul]
    apply sumFin_congr; intro k
    cases (f (phi u) k != f (phi v) k) <;> simp
  have h2L : 2 * sumFin 5 (fun i => alpha i * H.entropy (lhsReg i)) =
      sumFin n (fun u => sumFin n (fun v => H.w u v * hamDist5 alpha (phi u) (phi v))) := by
    rw [← sumFin_mul]
    have hcongr : sumFin 5 (fun i => 2 * (alpha i * H.entropy (lhsReg i))) =
                  sumFin 5 (fun i => alpha i * (2 * H.cutWeight (Y i))) := by
      apply sumFin_congr; intro i
      rw [H.entropy_eq_of_isMinCut (hY i)]
      rw [← Int.mul_assoc, Int.mul_comm 2 (alpha i), Int.mul_assoc]
    rw [hcongr]
    rw [sumFin_congr (fun i => by rw [two_mul_cutWeight_eq_symm_sum H (Y i), ← sumFin_mul])]
    rw [sumFin_comm]
    apply sumFin_congr; intro u
    have hinner : sumFin 5 (fun i => alpha i * sumFin n (fun v => if Y i u != Y i v then H.w u v else 0)) =
                  sumFin n (fun v => H.w u v * hamDist5 alpha (phi u) (phi v)) := by
      rw [sumFin_congr (fun i => by rw [← sumFin_mul])]
      rw [sumFin_comm]
      apply sumFin_congr; intro v
      unfold hamDist5
      rw [← sumFin_mul]
      apply sumFin_congr; intro i
      have hfu : fromBit5 (phi u) i = Y i u := fromBit5_toBit5 (fun j => Y j u) i
      have hfv : fromBit5 (phi v) i = Y i v := fromBit5_toBit5 (fun j => Y j v) i
      rw [hfu, hfv]
      cases (Y i u != Y i v) <;> simp [Int.mul_comm]
    exact hinner
  have hmid : sumFin n (fun u => sumFin n (fun v => H.w u v * binDist M (f (phi u)) (f (phi v)))) ≤
              sumFin n (fun u => sumFin n (fun v => H.w u v * hamDist5 alpha (phi u) (phi v))) := by
    apply sumFin_le; intro u
    apply sumFin_le; intro v
    exact Int.mul_le_mul_of_nonneg_left
      (hamming1_implies_all_pairs f alpha hH1 (phi u) (phi v))
      (H.w_nonneg u v)
  omega

/-! ### 13.3 Weak Max-Flow / Edge-Disjoint-Path Lower Bound Theorem -/

def uEdge {n : Nat} (u v : Fin n) : Nat × Nat :=
  if u.val ≤ v.val then (u.val, v.val) else (v.val, u.val)

def pathEdges {n : Nat} : List (Fin n) → List (Fin n × Fin n)
  | [] => []
  | [_] => []
  | u :: v :: rest => (u, v) :: pathEdges (v :: rest)

def validPath {n c : Nat} (G : WeightedGraph n c) (S : Fin c → Bool) (p : List (Fin n)) : Bool :=
  match p with
  | [] => false
  | u :: rest =>
    match G.bdy u with
    | none => false
    | some col0 =>
      if !S col0 then false
      else
        let rec checkSteps (cur : Fin n) : List (Fin n) → Bool
          | [] =>
            match G.bdy cur with
            | none => false
            | some col1 => !S col1
          | nxt :: tl =>
            decide (1 ≤ G.w cur nxt) && checkSteps nxt tl
        checkSteps u rest

def noDupPairs : List (Nat × Nat) → Bool
  | [] => true
  | e :: rest => !(rest.any (fun x => x == e)) && noDupPairs rest

def validEdgeDisjointPacking {n c : Nat} (G : WeightedGraph n c) (S : Fin c → Bool)
    (ps : List (List (Fin n))) : Bool :=
  ps.all (validPath G S) &&
  noDupPairs ((ps.flatMap pathEdges).map (fun e => uEdge e.1 e.2))

theorem validPath_has_crossing_edge {n c : Nat} (G : WeightedGraph n c) (S : Fin c → Bool)
    (Y : Fin n → Bool) (hHom : G.Homologous S Y) (p : List (Fin n))
    (hp : validPath G S p = true) :
    ∃ e ∈ pathEdges p, Y e.1 = true ∧ Y e.2 = false ∧ 1 ≤ G.w e.1 e.2 := by
  cases p with
  | nil => simp [validPath] at hp
  | cons u rest =>
    simp only [validPath] at hp
    cases hbu : G.bdy u with
    | none => simp [hbu] at hp
    | some col0 =>
      simp only [hbu] at hp
      cases hs0 : S col0 with
      | false => simp [hs0] at hp
      | true =>
        simp only [hs0, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hp
        have hYu : Y u = true := by rw [hHom u col0 hbu, hs0]
        -- Induction on rest!
        suffices ∀ (cur : Fin n) (tl : List (Fin n)),
            Y cur = true →
            validPath.checkSteps G S cur tl = true →
            ∃ e ∈ pathEdges (cur :: tl), Y e.1 = true ∧ Y e.2 = false ∧ 1 ≤ G.w e.1 e.2 from
          this u rest hYu hp
        intro cur tl
        induction tl generalizing cur with
        | nil =>
          intro hYcur hchk
          simp only [validPath.checkSteps] at hchk
          cases hbc : G.bdy cur with
          | none => simp [hbc] at hchk
          | some col1 =>
            simp only [hbc] at hchk
            have hS1 : S col1 = false := by cases h : S col1 <;> simp_all
            have hYc : Y cur = false := by rw [hHom cur col1 hbc, hS1]
            rw [hYcur] at hYc; cases hYc
        | cons nxt tl' ih =>
          intro hYcur hchk
          simp only [validPath.checkSteps, Bool.and_eq_true, decide_eq_true_eq] at hchk
          cases hYnxt : Y nxt with
          | false =>
            exact ⟨(cur, nxt), by simp [pathEdges], hYcur, hYnxt, hchk.1⟩
          | true =>
            obtain ⟨e, he, hy1, hy2, hw⟩ := ih nxt hYnxt hchk.2
            exact ⟨e, by simp [pathEdges]; exact Or.inr he, hy1, hy2, hw⟩

theorem noDupPairs_nodup : ∀ (L : List (Nat × Nat)), noDupPairs L = true → L.Nodup
  | [], _ => List.nodup_nil
  | e :: rest, h => by
    simp only [noDupPairs, Bool.and_eq_true, Bool.not_eq_true', List.any_eq_false] at h
    refine List.nodup_cons.mpr ⟨?_, noDupPairs_nodup rest h.2⟩
    intro hmem
    have := h.1 e hmem
    simp at this

theorem nodup_uEdge_implies_nodup_pairs {n : Nat} (es : List (Fin n × Fin n))
    (hnd : (es.map (fun e => uEdge e.1 e.2)).Nodup) : es.Nodup := by
  induction es with
  | nil => exact List.nodup_nil
  | cons hd tl ih =>
    simp only [List.map_cons, List.nodup_cons] at hnd
    refine List.nodup_cons.mpr ⟨?_, ih hnd.2⟩
    intro hmem
    exact hnd.1 (List.mem_map.mpr ⟨hd, hmem, rfl⟩)

theorem sumFin_pair_indicator {n : Nat} (a b : Fin n) :
    sumFin n (fun u => sumFin n (fun v => if u == a && v == b then (1 : Int) else 0)) = 1 := by
  have h1 : ∀ u : Fin n,
      sumFin n (fun v => if u == a && v == b then (1 : Int) else 0) = if u = a then 1 else 0 := by
    intro u
    by_cases hua : u = a
    · subst hua
      have hc : sumFin n (fun v => if u == u && v == b then (1 : Int) else 0) =
                (sumFinNat n (fun v => if v = b then 1 else 0) : Int) := by
        have hnat : ∀ (m : Nat) (f : Fin m → Nat), (sumFinNat m f : Int) = sumFin m (fun i => (f i : Int)) := by
          intro m f; induction m with
          | zero => rfl
          | succ m ihm => simp [sumFinNat, sumFin, ihm]
        rw [hnat]
        apply sumFin_congr; intro v
        by_cases hvb : v = b <;> simp [hvb]
      rw [hc, sumFinNat_ite_eq b 1]; simp
    · have hne : (u == a) = false := beq_false_of_ne hua
      simp [hne, hua, sumFin_zero]
  rw [sumFin_congr h1]
  have hnat : ∀ (m : Nat) (f : Fin m → Nat), (sumFinNat m f : Int) = sumFin m (fun i => (f i : Int)) := by
    intro m f; induction m with
    | zero => rfl
    | succ m ihm => simp [sumFinNat, sumFin, ihm]
  have hc : sumFin n (fun u => if u = a then (1 : Int) else 0) =
            (sumFinNat n (fun u => if u = a then 1 else 0) : Int) := by
    rw [hnat]; apply sumFin_congr; intro u; by_cases h : u = a <;> simp [h]
  rw [hc, sumFinNat_ite_eq a 1]; rfl

theorem nodup_crossing_edges_le_cutWeight {n c : Nat} (G : WeightedGraph n c) (Y : Fin n → Bool)
    (es : List (Fin n × Fin n))
    (hnd : es.Nodup)
    (hcross : ∀ e ∈ es, Y e.1 = true ∧ Y e.2 = false ∧ 1 ≤ G.w e.1 e.2) :
    (es.length : Int) ≤ G.cutWeight Y := by
  -- Express es.length as double sum of membership indicator!
  have hlen : ∀ (L : List (Fin n × Fin n)), L.Nodup →
      (L.length : Int) = sumFin n (fun u => sumFin n (fun v => if L.any (fun e => e.1 == u && e.2 == v) then 1 else 0)) := by
    intro L
    induction L with
    | nil =>
      intro _
      simp [sumFin_zero]
    | cons hd tl ih =>
      intro hndL
      rw [List.nodup_cons] at hndL
      have htl := ih hndL.2
      simp only [List.length_cons]
      have hpt : ∀ u v : Fin n,
          (if (hd :: tl).any (fun e => e.1 == u && e.2 == v) then (1 : Int) else 0) =
          (if u == hd.1 && v == hd.2 then 1 else 0) + (if tl.any (fun e => e.1 == u && e.2 == v) then 1 else 0) := by
        intro u v
        by_cases heq : hd.1 = u ∧ hd.2 = v
        · rcases heq with ⟨h1, h2⟩
          have hnot : tl.any (fun e => e.1 == u && e.2 == v) = false := by
            rw [List.any_eq_false]
            intro e he
            by_cases h12 : e.1 = u ∧ e.2 = v
            · exfalso; apply hndL.1
              have : hd = e := Prod.ext (h1.trans h12.1.symm) (h2.trans h12.2.symm)
              rw [this]; exact he
            · simp only [Bool.and_eq_true, beq_iff_eq]; exact h12
          simp [h1, h2, hnot]
        · have hne1 : (hd.1 == u && hd.2 == v) = false := by
            by_cases h1 : hd.1 = u
            · have h2 : hd.2 ≠ v := fun hh => heq ⟨h1, hh⟩
              simp [h1, beq_false_of_ne h2]
            · simp [beq_false_of_ne h1]
          have hne2 : (u == hd.1 && v == hd.2) = false := by
            by_cases h1 : u = hd.1
            · have h2 : v ≠ hd.2 := fun hh => heq ⟨h1.symm, hh.symm⟩
              simp [h1, beq_false_of_ne h2]
            · simp [beq_false_of_ne h1]
          simp [hne1, hne2]
      rw [sumFin_congr (fun u => sumFin_congr (fun v => hpt u v))]
      rw [sumFin_congr (fun u => sumFin_add _ _)]
      rw [sumFin_add, sumFin_pair_indicator, ← htl]
      omega
  rw [hlen es hnd]
  show _ ≤ G.edgeSum Y (fun v => !Y v)
  unfold WeightedGraph.edgeSum
  apply sumFin_le; intro u
  apply sumFin_le; intro v
  by_cases hany : es.any (fun e => e.1 == u && e.2 == v) = true
  · have hany' := hany
    rw [List.any_eq_true] at hany'
    obtain ⟨e, he, hbe⟩ := hany'
    simp only [Bool.and_eq_true, beq_iff_eq] at hbe
    have hc := hcross e he
    rw [hbe.1, hbe.2] at hc
    simp only [hany, ↓reduceIte, hc.1, hc.2.1, Bool.not_false, Bool.and_self]
    exact hc.2.2
  · have hf : es.any (fun e => e.1 == u && e.2 == v) = false := Bool.eq_false_iff.mpr hany
    simp only [hf, Bool.false_eq_true, ↓reduceIte]
    split
    · exact G.w_nonneg u v
    · omega

theorem pick_disjoint_crossing_edges {n c : Nat} (G : WeightedGraph n c) (S : Fin c → Bool)
    (Y : Fin n → Bool) (hHom : G.Homologous S Y) :
    ∀ (ps : List (List (Fin n))),
      ps.all (validPath G S) = true →
      ((ps.flatMap pathEdges).map (fun e => uEdge e.1 e.2)).Nodup →
      ∃ es : List (Fin n × Fin n),
        es.length = ps.length ∧
        (es.map (fun e => uEdge e.1 e.2)).Nodup ∧
        (∀ e ∈ es, e ∈ ps.flatMap pathEdges ∧ Y e.1 = true ∧ Y e.2 = false ∧ 1 ≤ G.w e.1 e.2)
  | [], _, _ => ⟨[], rfl, List.nodup_nil, by intro _ h; cases h⟩
  | p :: rest, hall, hnd => by
    simp only [List.all_cons, Bool.and_eq_true] at hall
    simp only [List.flatMap_cons, List.map_append] at hnd
    have hnd_rest : ((rest.flatMap pathEdges).map (fun e => uEdge e.1 e.2)).Nodup :=
      (List.nodup_append.mp hnd).2.1
    have hdisj := (List.nodup_append.mp hnd).2.2
    obtain ⟨ep, hep_in, hYp1, hYp2, hwp⟩ := validPath_has_crossing_edge G S Y hHom p hall.1
    obtain ⟨es, hlen, hnd_es, hmem_es⟩ := pick_disjoint_crossing_edges G S Y hHom rest hall.2 hnd_rest
    refine ⟨ep :: es, by simp [hlen], ?_, ?_⟩
    · simp only [List.map_cons, List.nodup_cons]
      refine ⟨?_, hnd_es⟩
      intro hmem
      rw [List.mem_map] at hmem
      obtain ⟨e', he', hueq⟩ := hmem
      have he'_in := (hmem_es e' he').1
      exact hdisj (uEdge ep.1 ep.2) (List.mem_map.mpr ⟨ep, hep_in, rfl⟩)
                  (uEdge e'.1 e'.2) (List.mem_map.mpr ⟨e', he'_in, rfl⟩) hueq.symm
    · intro e he
      rcases List.mem_cons.mp he with rfl | htl
      · exact ⟨List.mem_flatMap.mpr ⟨p, List.mem_cons_self .., hep_in⟩, hYp1, hYp2, hwp⟩
      · obtain ⟨hin, hy1, hy2, hw⟩ := hmem_es e htl
        exact ⟨by simp only [List.flatMap_cons, List.mem_append]; exact Or.inr hin, hy1, hy2, hw⟩

theorem packing_le_entropy {n c : Nat} (G : WeightedGraph n c) (S : Fin c → Bool)
    (ps : List (List (Fin n))) (hpack : validEdgeDisjointPacking G S ps = true) :
    (ps.length : Int) ≤ G.entropy S := by
  simp only [validEdgeDisjointPacking, Bool.and_eq_true] at hpack
  obtain ⟨Y, hY⟩ := G.exists_minCut S
  rw [G.entropy_eq_of_isMinCut hY]
  have hnd := noDupPairs_nodup _ hpack.2
  obtain ⟨es, hlen, hnd_u, hcross⟩ := pick_disjoint_crossing_edges G S Y hY.1 ps hpack.1 hnd
  have hnd_e := nodup_uEdge_implies_nodup_pairs es hnd_u
  have hle := nodup_crossing_edges_le_cutWeight G Y es hnd_e (fun e he => (hcross e he).2)
  omega

/-! ### 13.4 Concrete 32-Vertex Pure Unit-Weight `C₆ ∨ C₆` Bouquet Cactus (`WeightedGraph 32 10`) -/

def maskReg (m : Nat) : Fin 10 → Bool :=
  fun col => ((m >>> col.val) &&& 1) == 1

def cactusAdjRow (u : Fin 32) : Nat :=
  match u.val with

  | 0 => 3170
  | 1 => 4198405
  | 2 => 8396810
  | 3 => 16793620
  | 4 => 33587240
  | 5 => 67174417
  | 6 => 134348929
  | 7 => 268697920
  | 8 => 537395840
  | 9 => 1074791680
  | 10 => 2149581313
  | 11 => 1
  | 12 => 2
  | 13 => 4
  | 14 => 8
  | 15 => 16
  | 16 => 32
  | 17 => 64
  | 18 => 128
  | 19 => 256
  | 20 => 512
  | 21 => 1024
  | 22 => 2
  | 23 => 4
  | 24 => 8
  | 25 => 16
  | 26 => 32
  | 27 => 64
  | 28 => 128
  | 29 => 256
  | 30 => 512
  | 31 => 1024
  | _ => 0

def cactusAdj (u v : Fin 32) : Bool :=
  ((cactusAdjRow u >>> v.val) &&& 1) == 1

theorem cactusAdj_sym : ∀ u v : Fin 32, cactusAdj u v = cactusAdj v u := by decide
theorem cactusAdj_self : ∀ u : Fin 32, cactusAdj u u = false := by decide

def cactusBdy : Fin 32 → Option (Fin 10)
  | ⟨u, _⟩ =>
    match u with

    | 11 => some ⟨0, by omega⟩
    | 12 => some ⟨1, by omega⟩
    | 13 => some ⟨0, by omega⟩
    | 14 => some ⟨1, by omega⟩
    | 15 => some ⟨0, by omega⟩
    | 16 => some ⟨1, by omega⟩
    | 17 => some ⟨1, by omega⟩
    | 18 => some ⟨0, by omega⟩
    | 19 => some ⟨1, by omega⟩
    | 20 => some ⟨0, by omega⟩
    | 21 => some ⟨1, by omega⟩
    | 22 => some ⟨2, by omega⟩
    | 23 => some ⟨6, by omega⟩
    | 24 => some ⟨7, by omega⟩
    | 25 => some ⟨8, by omega⟩
    | 26 => some ⟨3, by omega⟩
    | 27 => some ⟨4, by omega⟩
    | 28 => some ⟨6, by omega⟩
    | 29 => some ⟨9, by omega⟩
    | 30 => some ⟨8, by omega⟩
    | 31 => some ⟨5, by omega⟩
    | _ => none

/-- The 32-vertex pure unit-weight `C₆ ∨ C₆` bouquet cactus (`11v_6+6_N9_27_49`, `a₀ = 1`) in
    standard Bao–Nezami–Ooguri–Pal–Sully–Walter / Ju–Czech degree-1 external-boundary form:
    `11` bulk vertices (`0..10`) forming two edge-disjoint 6-cycles `0-1-2-3-4-5-0` and
    `0-6-7-8-9-10-0` glued at hub `0`, plus `11` degree-1 `A`/`B` leaves (`11..21`, with
    leaf `11 + v` attached to bulk `v`) and `10` degree-1 `C..J` leaves (`22..31`, with
    leaf `21 + v` attached to bulk `v` for `v = 1..10`). -/
def cactusC66 : WeightedGraph 32 10 where
  w u v := if cactusAdj u v then 1 else 0
  w_sym u v := by simp [cactusAdj_sym u v]
  w_self u := by simp [cactusAdj_self u]
  w_nonneg u v := by cases cactusAdj u v <;> decide
  bdy := cactusBdy

/-- The unique inclusion-minimal minimum `AB`-cut `E_min(AB)` of `cactusC66`:
    all `11` bulk vertices `0..10` plus all `11` `A`/`B` degree-1 leaves `11..21` (`22` vertices). -/
def cactusEminAB (u : Fin 32) : Bool := decide (u.val < 22)

/-- Full-graph pure cactus certification on ALL `32` vertices of `cactusC66`:
    1. `|V| = 32`, `2|E| = 66` (`|E| = 33`), hence `b₁(cactusC66) = |E| - |V| + 1 = 2` (connected);
    2. Every external boundary vertex (`u ≥ 11`) has exact degree `1` (pendant leaf / bridge);
    3. Removing hub `0` leaves two disjoint 5-vertex paths `{1..5}` and `{6..10}` in the bulk
       (so every edge of the entire 32-vertex graph lies in at most one simple cycle: pure cactus,
       no `K₄ - e`, `K₄`, or `K₂,₃` minor!). -/
theorem cactusC66_full_pure_cactus :
    countFin 32 (fun _ => true) = 32 ∧
    countPairs (fun u v => cactusC66.hasEdge u v) = 66 ∧
    (∀ u : Fin 32, 11 ≤ u.val → countFin 32 (fun v => cactusAdj u v) = 1) ∧
    (∀ u : Fin 32, 1 ≤ u.val → u.val ≤ 5 →
      ∀ v : Fin 32, 6 ≤ v.val → v.val ≤ 10 → cactusAdj u v = false) ∧
    (∀ u : Fin 32, 1 ≤ u.val → u.val ≤ 10 →
      countFin 32 (fun v => decide (v.val < 11) && cactusAdj u v) = 2) := by
  decide

/-- Exact `E_min(AB)` circuit rank on `cactusC66` using the EXACT same `countFin` / `countPairs`
    predicates as Theorem 1: `|V(E_min(AB))| = 22`, `2|E(E_min(AB))| = 46 = 2*22 + 2`, i.e.,
    `b₁(E_min(AB)) = 2`! -/
theorem cactusC66_emin_ab_circuit_rank :
    countFin 32 cactusEminAB = 22 ∧
    countPairs (fun u v => cactusEminAB u && cactusEminAB v && cactusC66.hasEdge u v) = 46 := by
  decide

/-- Helper: build the 10 edge-disjoint pendant crossing edges for any homologous `AB`-cut `Y`
    (for each `v ∈ {1..10}`, either `(v, 21+v)` if `Y v = true` or `(11+v, v)` if `Y v = false`). -/
def abPendantCrossEdge (Y : Fin 32 → Bool) (v : Nat) (hv1 : 1 ≤ v) (hv10 : v ≤ 10) : Fin 32 × Fin 32 :=
  if Y ⟨v, by omega⟩ then (⟨v, by omega⟩, ⟨21 + v, by omega⟩)
  else (⟨11 + v, by omega⟩, ⟨v, by omega⟩)

def abPendantCrossList (Y : Fin 32 → Bool) : List (Fin 32 × Fin 32) :=
  [ abPendantCrossEdge Y 1 (by omega) (by omega),
    abPendantCrossEdge Y 2 (by omega) (by omega),
    abPendantCrossEdge Y 3 (by omega) (by omega),
    abPendantCrossEdge Y 4 (by omega) (by omega),
    abPendantCrossEdge Y 5 (by omega) (by omega),
    abPendantCrossEdge Y 6 (by omega) (by omega),
    abPendantCrossEdge Y 7 (by omega) (by omega),
    abPendantCrossEdge Y 8 (by omega) (by omega),
    abPendantCrossEdge Y 9 (by omega) (by omega),
    abPendantCrossEdge Y 10 (by omega) (by omega) ]

private theorem cactusC66_w_ext (k : Fin 32) (_ : 1 ≤ k.val) (hk : k.val ≤ 10) :
    1 ≤ cactusC66.w k ⟨21 + k.val, by omega⟩ := by
  revert k; decide

private theorem cactusC66_w_ab (k : Fin 32) (_ : 1 ≤ k.val) (hk : k.val ≤ 10) :
    1 ≤ cactusC66.w ⟨11 + k.val, by omega⟩ k := by
  revert k; decide

private theorem abPendantCrossEdge_props (Y : Fin 32 → Bool)
    (hHom : cactusC66.Homologous (regAB ⟨0, by omega⟩ ⟨1, by omega⟩) Y)
    (v : Nat) (hv1 : 1 ≤ v) (hv10 : v ≤ 10) :
    let e := abPendantCrossEdge Y v hv1 hv10
    Y e.1 = true ∧ Y e.2 = false ∧ 1 ≤ cactusC66.w e.1 e.2 ∧
    (uEdge e.1 e.2).1 = v ∧ 12 ≤ (uEdge e.1 e.2).2 := by
  have hAB : Y ⟨11 + v, by omega⟩ = true := by
    have hv : v = 1 ∨ v = 2 ∨ v = 3 ∨ v = 4 ∨ v = 5 ∨ v = 6 ∨ v = 7 ∨ v = 8 ∨ v = 9 ∨ v = 10 := by omega
    rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact hHom ⟨12, by omega⟩ ⟨1, by omega⟩ rfl
    · exact hHom ⟨13, by omega⟩ ⟨0, by omega⟩ rfl
    · exact hHom ⟨14, by omega⟩ ⟨1, by omega⟩ rfl
    · exact hHom ⟨15, by omega⟩ ⟨0, by omega⟩ rfl
    · exact hHom ⟨16, by omega⟩ ⟨1, by omega⟩ rfl
    · exact hHom ⟨17, by omega⟩ ⟨1, by omega⟩ rfl
    · exact hHom ⟨18, by omega⟩ ⟨0, by omega⟩ rfl
    · exact hHom ⟨19, by omega⟩ ⟨1, by omega⟩ rfl
    · exact hHom ⟨20, by omega⟩ ⟨0, by omega⟩ rfl
    · exact hHom ⟨21, by omega⟩ ⟨1, by omega⟩ rfl
  have hExt : Y ⟨21 + v, by omega⟩ = false := by
    have hv : v = 1 ∨ v = 2 ∨ v = 3 ∨ v = 4 ∨ v = 5 ∨ v = 6 ∨ v = 7 ∨ v = 8 ∨ v = 9 ∨ v = 10 := by omega
    rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact hHom ⟨22, by omega⟩ ⟨2, by omega⟩ rfl
    · exact hHom ⟨23, by omega⟩ ⟨6, by omega⟩ rfl
    · exact hHom ⟨24, by omega⟩ ⟨7, by omega⟩ rfl
    · exact hHom ⟨25, by omega⟩ ⟨8, by omega⟩ rfl
    · exact hHom ⟨26, by omega⟩ ⟨3, by omega⟩ rfl
    · exact hHom ⟨27, by omega⟩ ⟨4, by omega⟩ rfl
    · exact hHom ⟨28, by omega⟩ ⟨6, by omega⟩ rfl
    · exact hHom ⟨29, by omega⟩ ⟨9, by omega⟩ rfl
    · exact hHom ⟨30, by omega⟩ ⟨8, by omega⟩ rfl
    · exact hHom ⟨31, by omega⟩ ⟨5, by omega⟩ rfl
  have hw1 : 1 ≤ cactusC66.w ⟨v, by omega⟩ ⟨21 + v, by omega⟩ :=
    cactusC66_w_ext ⟨v, by omega⟩ hv1 hv10
  have hw2 : 1 ≤ cactusC66.w ⟨11 + v, by omega⟩ ⟨v, by omega⟩ :=
    cactusC66_w_ab ⟨v, by omega⟩ hv1 hv10
  unfold abPendantCrossEdge
  cases hYv : Y ⟨v, by omega⟩
  · simp [hYv, hAB, hw2, uEdge]
    split <;> omega
  · simp [hYv, hExt, hw1, uEdge]
    omega

private theorem abPendantCrossList_nodup (Y : Fin 32 → Bool)
    (hHom : cactusC66.Homologous (regAB ⟨0, by omega⟩ ⟨1, by omega⟩) Y) :
    ((abPendantCrossList Y).map (fun e => uEdge e.1 e.2)).Nodup := by
  have p1 := (abPendantCrossEdge_props Y hHom 1 (by omega) (by omega)).2.2.2.1
  have p2 := (abPendantCrossEdge_props Y hHom 2 (by omega) (by omega)).2.2.2.1
  have p3 := (abPendantCrossEdge_props Y hHom 3 (by omega) (by omega)).2.2.2.1
  have p4 := (abPendantCrossEdge_props Y hHom 4 (by omega) (by omega)).2.2.2.1
  have p5 := (abPendantCrossEdge_props Y hHom 5 (by omega) (by omega)).2.2.2.1
  have p6 := (abPendantCrossEdge_props Y hHom 6 (by omega) (by omega)).2.2.2.1
  have p7 := (abPendantCrossEdge_props Y hHom 7 (by omega) (by omega)).2.2.2.1
  have p8 := (abPendantCrossEdge_props Y hHom 8 (by omega) (by omega)).2.2.2.1
  have p9 := (abPendantCrossEdge_props Y hHom 9 (by omega) (by omega)).2.2.2.1
  have p10 := (abPendantCrossEdge_props Y hHom 10 (by omega) (by omega)).2.2.2.1
  simp only [abPendantCrossList, List.map_cons, List.map_nil, List.nodup_cons, List.mem_cons,
    List.not_mem_nil, or_false, not_or, not_false_eq_true, List.nodup_nil, and_true]
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩,
          ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩,
          ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩,
          ⟨?_, ?_, ?_, ?_, ?_, ?_⟩,
          ⟨?_, ?_, ?_, ?_, ?_⟩,
          ⟨?_, ?_, ?_, ?_⟩,
          ⟨?_, ?_, ?_⟩,
          ⟨?_, ?_⟩,
          ?_⟩ <;> intro heq <;> have hfst := congrArg Prod.fst heq <;> omega

private theorem abPendantCrossList_cross (Y : Fin 32 → Bool)
    (hHom : cactusC66.Homologous (regAB ⟨0, by omega⟩ ⟨1, by omega⟩) Y) :
    ∀ e ∈ abPendantCrossList Y, Y e.1 = true ∧ Y e.2 = false ∧ 1 ≤ cactusC66.w e.1 e.2 ∧
      12 ≤ (uEdge e.1 e.2).2 := by
  intro e he
  simp only [abPendantCrossList, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · have h := abPendantCrossEdge_props Y hHom 1 (by omega) (by omega); exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.2⟩
  · have h := abPendantCrossEdge_props Y hHom 2 (by omega) (by omega); exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.2⟩
  · have h := abPendantCrossEdge_props Y hHom 3 (by omega) (by omega); exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.2⟩
  · have h := abPendantCrossEdge_props Y hHom 4 (by omega) (by omega); exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.2⟩
  · have h := abPendantCrossEdge_props Y hHom 5 (by omega) (by omega); exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.2⟩
  · have h := abPendantCrossEdge_props Y hHom 6 (by omega) (by omega); exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.2⟩
  · have h := abPendantCrossEdge_props Y hHom 7 (by omega) (by omega); exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.2⟩
  · have h := abPendantCrossEdge_props Y hHom 8 (by omega) (by omega); exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.2⟩
  · have h := abPendantCrossEdge_props Y hHom 9 (by omega) (by omega); exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.2⟩
  · have h := abPendantCrossEdge_props Y hHom 10 (by omega) (by omega); exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.2⟩

private theorem no_low_crossing_edge_of_ab_minCut (Y : Fin 32 → Bool)
    (hHom : cactusC66.Homologous (regAB ⟨0, by omega⟩ ⟨1, by omega⟩) Y)
    (hle10 : cactusC66.cutWeight Y ≤ 10)
    (u v : Fin 32) (hu : u.val ≤ 11) (hv : v.val ≤ 11)
    (hYu : Y u = true) (hYv : Y v = false) (hw : 1 ≤ cactusC66.w u v) : False := by
  let es := (u, v) :: abPendantCrossList Y
  have hnd_u : (es.map (fun e => uEdge e.1 e.2)).Nodup := by
    simp only [es, List.map_cons, List.nodup_cons]
    refine ⟨?_, abPendantCrossList_nodup Y hHom⟩
    intro hmem
    rw [List.mem_map] at hmem
    obtain ⟨e, he, heq⟩ := hmem
    have hge12 := (abPendantCrossList_cross Y hHom e he).2.2.2
    have hle11 : (uEdge u v).2 ≤ 11 := by unfold uEdge; split <;> omega
    have hsnd := congrArg Prod.snd heq
    omega
  have hnd_e := nodup_uEdge_implies_nodup_pairs es hnd_u
  have hcross : ∀ e ∈ es, Y e.1 = true ∧ Y e.2 = false ∧ 1 ≤ cactusC66.w e.1 e.2 := by
    intro e he
    rcases List.mem_cons.mp he with rfl | htl
    · exact ⟨hYu, hYv, hw⟩
    · have h := abPendantCrossList_cross Y hHom e htl; exact ⟨h.1, h.2.1, h.2.2.1⟩
  have hge11 := nodup_crossing_edges_le_cutWeight cactusC66 Y es hnd_e hcross
  have hlen : (es.length : Int) = 11 := rfl
  omega

/-- `cactusEminAB` (`0..21`) is the UNIQUE minimum `AB`-cut of `cactusC66` (hence its exact
    inclusion-minimal minimum `AB`-cut `IsMinimalMinCut`!), matching Theorem 1 verbatim. -/
theorem cactusC66_isMinimalMinCut_AB :
    cactusC66.IsMinimalMinCut (regAB ⟨0, by omega⟩ ⟨1, by omega⟩) cactusEminAB := by
  have hHomE : cactusC66.Homologous (regAB ⟨0, by omega⟩ ⟨1, by omega⟩) cactusEminAB := by
    intro u col hb
    revert u col hb
    decide
  have hcwE : cactusC66.cutWeight cactusEminAB = 10 := by decide
  have hge10 : ∀ Y, cactusC66.Homologous (regAB ⟨0, by omega⟩ ⟨1, by omega⟩) Y → 10 ≤ cactusC66.cutWeight Y := by
    intro Y hHom
    have hnd_e := nodup_uEdge_implies_nodup_pairs (abPendantCrossList Y) (abPendantCrossList_nodup Y hHom)
    have hcross : ∀ e ∈ abPendantCrossList Y, Y e.1 = true ∧ Y e.2 = false ∧ 1 ≤ cactusC66.w e.1 e.2 :=
      fun e he => let h := abPendantCrossList_cross Y hHom e he; ⟨h.1, h.2.1, h.2.2.1⟩
    have hle := nodup_crossing_edges_le_cutWeight cactusC66 Y (abPendantCrossList Y) hnd_e hcross
    have hlen : ((abPendantCrossList Y).length : Int) = 10 := rfl
    omega
  refine ⟨⟨hHomE, fun Y hHom => by have := hge10 Y hHom; omega⟩, ?_⟩
  intro Y hY
  have hle10 : cactusC66.cutWeight Y ≤ 10 := by
    have := hY.2 cactusEminAB hHomE; omega
  have step : ∀ (a b : Fin 32), a.val ≤ 11 → b.val ≤ 11 → 1 ≤ cactusC66.w a b → Y a = true → Y b = true := by
    intro a b ha hb hw hYa
    cases hYb : Y b
    · exfalso; exact no_low_crossing_edge_of_ab_minCut Y hY.1 hle10 a b ha hb hYa hYb hw
    · rfl
  have hY11 : Y ⟨11, by decide⟩ = true := hY.1 ⟨11, by decide⟩ ⟨0, by decide⟩ rfl
  have hY0 : Y ⟨0, by decide⟩ = true := step ⟨11, by decide⟩ ⟨0, by decide⟩ (by decide) (by decide) (by decide) hY11
  have hY1 : Y ⟨1, by decide⟩ = true := step ⟨0, by decide⟩ ⟨1, by decide⟩ (by decide) (by decide) (by decide) hY0
  have hY2 : Y ⟨2, by decide⟩ = true := step ⟨1, by decide⟩ ⟨2, by decide⟩ (by decide) (by decide) (by decide) hY1
  have hY3 : Y ⟨3, by decide⟩ = true := step ⟨2, by decide⟩ ⟨3, by decide⟩ (by decide) (by decide) (by decide) hY2
  have hY4 : Y ⟨4, by decide⟩ = true := step ⟨3, by decide⟩ ⟨4, by decide⟩ (by decide) (by decide) (by decide) hY3
  have hY5 : Y ⟨5, by decide⟩ = true := step ⟨4, by decide⟩ ⟨5, by decide⟩ (by decide) (by decide) (by decide) hY4
  have hY6 : Y ⟨6, by decide⟩ = true := step ⟨0, by decide⟩ ⟨6, by decide⟩ (by decide) (by decide) (by decide) hY0
  have hY7 : Y ⟨7, by decide⟩ = true := step ⟨6, by decide⟩ ⟨7, by decide⟩ (by decide) (by decide) (by decide) hY6
  have hY8 : Y ⟨8, by decide⟩ = true := step ⟨7, by decide⟩ ⟨8, by decide⟩ (by decide) (by decide) (by decide) hY7
  have hY9 : Y ⟨9, by decide⟩ = true := step ⟨8, by decide⟩ ⟨9, by decide⟩ (by decide) (by decide) (by decide) hY8
  have hY10 : Y ⟨10, by decide⟩ = true := step ⟨9, by decide⟩ ⟨10, by decide⟩ (by decide) (by decide) (by decide) hY9
  have hEq : ∀ u : Fin 32, cactusEminAB u = true → Y u = true := by
    intro u hu
    simp only [cactusEminAB, decide_eq_true_eq] at hu
    have hval : u.val = 0 ∨ u.val = 1 ∨ u.val = 2 ∨ u.val = 3 ∨ u.val = 4 ∨ u.val = 5 ∨
        u.val = 6 ∨ u.val = 7 ∨ u.val = 8 ∨ u.val = 9 ∨ u.val = 10 ∨ u.val = 11 ∨
        u.val = 12 ∨ u.val = 13 ∨ u.val = 14 ∨ u.val = 15 ∨ u.val = 16 ∨ u.val = 17 ∨
        u.val = 18 ∨ u.val = 19 ∨ u.val = 20 ∨ u.val = 21 := by omega
    rcases hval with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
    · rw [show u = ⟨0, by decide⟩ from Fin.ext h]; exact hY0
    · rw [show u = ⟨1, by decide⟩ from Fin.ext h]; exact hY1
    · rw [show u = ⟨2, by decide⟩ from Fin.ext h]; exact hY2
    · rw [show u = ⟨3, by decide⟩ from Fin.ext h]; exact hY3
    · rw [show u = ⟨4, by decide⟩ from Fin.ext h]; exact hY4
    · rw [show u = ⟨5, by decide⟩ from Fin.ext h]; exact hY5
    · rw [show u = ⟨6, by decide⟩ from Fin.ext h]; exact hY6
    · rw [show u = ⟨7, by decide⟩ from Fin.ext h]; exact hY7
    · rw [show u = ⟨8, by decide⟩ from Fin.ext h]; exact hY8
    · rw [show u = ⟨9, by decide⟩ from Fin.ext h]; exact hY9
    · rw [show u = ⟨10, by decide⟩ from Fin.ext h]; exact hY10
    · rw [show u = ⟨11, by decide⟩ from Fin.ext h]; exact hY11
    · rw [show u = ⟨12, by decide⟩ from Fin.ext h]; exact hY.1 ⟨12, by decide⟩ ⟨1, by decide⟩ rfl
    · rw [show u = ⟨13, by decide⟩ from Fin.ext h]; exact hY.1 ⟨13, by decide⟩ ⟨0, by decide⟩ rfl
    · rw [show u = ⟨14, by decide⟩ from Fin.ext h]; exact hY.1 ⟨14, by decide⟩ ⟨1, by decide⟩ rfl
    · rw [show u = ⟨15, by decide⟩ from Fin.ext h]; exact hY.1 ⟨15, by decide⟩ ⟨0, by decide⟩ rfl
    · rw [show u = ⟨16, by decide⟩ from Fin.ext h]; exact hY.1 ⟨16, by decide⟩ ⟨1, by decide⟩ rfl
    · rw [show u = ⟨17, by decide⟩ from Fin.ext h]; exact hY.1 ⟨17, by decide⟩ ⟨1, by decide⟩ rfl
    · rw [show u = ⟨18, by decide⟩ from Fin.ext h]; exact hY.1 ⟨18, by decide⟩ ⟨0, by decide⟩ rfl
    · rw [show u = ⟨19, by decide⟩ from Fin.ext h]; exact hY.1 ⟨19, by decide⟩ ⟨1, by decide⟩ rfl
    · rw [show u = ⟨20, by decide⟩ from Fin.ext h]; exact hY.1 ⟨20, by decide⟩ ⟨0, by decide⟩ rfl
    · rw [show u = ⟨21, by decide⟩ from Fin.ext h]; exact hY.1 ⟨21, by decide⟩ ⟨1, by decide⟩ rfl
  exact countFin_le hEq

/-! ### 13.5 The `L = 5`, `R = 27` (`32 × 44` Binary Contraction) Non-Superbalanced Inequality -/

def cactusAlpha (i : Fin 5) : Int :=
  match i.val with

  | 0 => 8
  | 1 => 8
  | 2 => 8
  | 3 => 8
  | 4 => 16
  | _ => 0

def cactusLhsMask (i : Fin 5) : Nat :=
  match i.val with

  | 0 => 198
  | 1 => 221
  | 2 => 394
  | 3 => 429
  | 4 => 62
  | _ => 0

def cactusLhsReg (i : Fin 5) : Fin 10 → Bool := maskReg (cactusLhsMask i)

def cactusRhsBinMask (k : Fin 44) : Nat :=
  match k.val with

  | 0 => 2
  | 1 => 2
  | 2 => 2
  | 3 => 2
  | 4 => 2
  | 5 => 2
  | 6 => 2
  | 7 => 2
  | 8 => 2
  | 9 => 2
  | 10 => 2
  | 11 => 2
  | 12 => 78
  | 13 => 114
  | 14 => 270
  | 15 => 306
  | 16 => 126
  | 17 => 126
  | 18 => 318
  | 19 => 318
  | 20 => 193
  | 21 => 254
  | 22 => 385
  | 23 => 446
  | 24 => 202
  | 25 => 237
  | 26 => 390
  | 27 => 413
  | 28 => 209
  | 29 => 209
  | 30 => 246
  | 31 => 246
  | 32 => 417
  | 33 => 417
  | 34 => 442
  | 35 => 442
  | 36 => 213
  | 37 => 214
  | 38 => 425
  | 39 => 426
  | 40 => 226
  | 41 => 249
  | 42 => 402
  | 43 => 437
  | _ => 0

def cactusRhsBinReg (k : Fin 44) : Fin 10 → Bool := maskReg (cactusRhsBinMask k)

def cactusRowBits (x : Fin 32) : Nat :=
  match x.val with

  | 0 => 0
  | 1 => 1240190877696
  | 2 => 2268582838272
  | 3 => 3508773531648
  | 4 => 4999418216448
  | 5 => 6239609094144
  | 6 => 7268001054720
  | 7 => 8508190949376
  | 8 => 9083995029504
  | 9 => 10324185907200
  | 10 => 11352576884736
  | 11 => 12592767762432
  | 12 => 14083412508672
  | 13 => 15323603140608
  | 14 => 16351995101184
  | 15 => 17592184995840
  | 16 => 6239525249024
  | 17 => 6239609155599
  | 18 => 15655033085952
  | 19 => 5758690258944
  | 20 => 6239609155599
  | 21 => 6239609159679
  | 22 => 7339187892224
  | 23 => 6239609155599
  | 24 => 12986952425472
  | 25 => 10637672443904
  | 26 => 11393653735424
  | 27 => 9005719048192
  | 28 => 6377014554624
  | 29 => 6239609155599
  | 30 => 3075392622592
  | 31 => 6239776886784
  | _ => 0

def cactusF (x : Fin 32) (k : Fin 44) : Bool :=
  ((cactusRowBits x >>> k.val) &&& 1) == 1

theorem cactusF_bdy :
    ∀ (col : Fin 10) (k : Fin 44),
      cactusF (toBit5 (fun i => cactusLhsReg i col)) k = cactusRhsBinReg k col := by
  decide

theorem cactusF_hamming1 :
    ∀ (x : Fin 32) (i : Fin 5),
      binDist 44 (cactusF x) (cactusF (flipBit5 x i)) ≤ cactusAlpha i := by
  decide

/-- The `L = 5, R = 27` non-superbalanced holographic entropy inequality in `evalIneq` format! -/
def cactusIneq : List (Int × (Fin 10 → Bool)) :=
  [
    (8, maskReg 198),
    (8, maskReg 221),
    (8, maskReg 394),
    (8, maskReg 429),
    (16, maskReg 62),
    (-12, maskReg 2),
    (-1, maskReg 78),
    (-1, maskReg 114),
    (-1, maskReg 270),
    (-1, maskReg 306),
    (-2, maskReg 126),
    (-2, maskReg 318),
    (-1, maskReg 193),
    (-1, maskReg 254),
    (-1, maskReg 385),
    (-1, maskReg 446),
    (-1, maskReg 202),
    (-1, maskReg 237),
    (-1, maskReg 390),
    (-1, maskReg 413),
    (-2, maskReg 209),
    (-2, maskReg 246),
    (-2, maskReg 417),
    (-2, maskReg 442),
    (-1, maskReg 213),
    (-1, maskReg 214),
    (-1, maskReg 425),
    (-1, maskReg 426),
    (-1, maskReg 226),
    (-1, maskReg 249),
    (-1, maskReg 402),
    (-1, maskReg 437)
  ]

theorem evalIneq_cactusIneq_eq (s : (Fin 10 → Bool) → Int) :
    evalIneq cactusIneq s =
      sumFin 5 (fun i => cactusAlpha i * s (cactusLhsReg i)) -
      sumFin 44 (fun k => s (cactusRhsBinReg k)) := by
  simp only [evalIneq, cactusIneq, List.foldr_cons, List.foldr_nil,
    sumFin, Fin.val_last, Fin.val_castSucc,
    cactusAlpha, cactusLhsReg, cactusLhsMask, cactusRhsBinReg, cactusRhsBinMask]
  omega

/-- THEOREM 3A (Universal Contraction-Certified Validity on ALL Finite Graphs `H : WeightedGraph n 10`!): -/
theorem cactusIneq_valid :
    ∀ (n : Nat) (H : WeightedGraph n 10), 0 ≤ evalIneq cactusIneq H.entropy := by
  intro n H
  rw [evalIneq_cactusIneq_eq]
  have h := contraction5_sound cactusAlpha cactusLhsReg cactusRhsBinReg cactusF cactusF_bdy cactusF_hamming1 H
  omega

/-- THEOREM 3B (Strict Non-Superbalance on `(A, B) = (0, 1)`: `⟨b_AB, cactusIneq⟩ = +4 > 0`): -/
theorem cactusIneq_non_superbalanced :
    evalIneq cactusIneq (bellVec ⟨0, by omega⟩ ⟨1, by omega⟩) = 4 := by
  decide

/-! ### 13.6 Exact Saturation & Positive Mutual Information on `cactusC66` -/

def cutFromMask (m : Nat) : Fin 32 → Bool :=
  fun u => ((m >>> u.val) &&& 1) == 1

def checkCutUpper (mS : Nat) (mY : Nat) (bound : Int) : Bool :=
  (List.finRange 32).all (fun u =>
    match cactusC66.bdy u with
    | none => true
    | some col => cutFromMask mY u == maskReg mS col) &&
  decide (cactusC66.cutWeight (cutFromMask mY) ≤ bound)

theorem entropy_le_of_checkCutUpper (mS mY : Nat) (bound : Int)
    (h : checkCutUpper mS mY bound = true) :
    cactusC66.entropy (maskReg mS) ≤ bound := by
  simp only [checkCutUpper, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at h
  have hHom : cactusC66.Homologous (maskReg mS) (cutFromMask mY) := by
    intro u col hbu
    have hu := h.1 u (List.mem_finRange u)
    simp only [hbu, beq_iff_eq] at hu
    exact hu
  have hspec := Classical.choose_spec (cactusC66.exists_minCut (maskReg mS))
  have hle := hspec.2 (cutFromMask mY) hHom
  exact Int.le_trans hle h.2


theorem cactusC66_lhs_0_le : cactusC66.entropy (maskReg 198) ≤ 8 :=
  entropy_le_of_checkCutUpper 198 300634126 8 (by decide)

theorem cactusC66_lhs_1_le : cactusC66.entropy (maskReg 221) ≤ 8 :=
  entropy_le_of_checkCutUpper 221 500476159 8 (by decide)

theorem cactusC66_lhs_2_le : cactusC66.entropy (maskReg 394) ≤ 8 :=
  entropy_le_of_checkCutUpper 394 1194020920 8 (by decide)

theorem cactusC66_lhs_3_le : cactusC66.entropy (maskReg 429) ≤ 8 :=
  entropy_le_of_checkCutUpper 429 3344215615 8 (by decide)

theorem cactusC66_lhs_4_le : cactusC66.entropy (maskReg 62) ≤ 7 :=
  entropy_le_of_checkCutUpper 62 2355844195 7 (by decide)

theorem cactusC66_ab_le : cactusC66.entropy (maskReg 3) ≤ 10 :=
  entropy_le_of_checkCutUpper 3 4194303 10 (by decide)

def rhsPack_0 : List (List (Fin 32)) :=
  [
    [⟨12, by omega⟩, ⟨1, by omega⟩, ⟨22, by omega⟩],
    [⟨14, by omega⟩, ⟨3, by omega⟩, ⟨24, by omega⟩],
    [⟨16, by omega⟩, ⟨5, by omega⟩, ⟨26, by omega⟩],
    [⟨17, by omega⟩, ⟨6, by omega⟩, ⟨27, by omega⟩],
    [⟨19, by omega⟩, ⟨8, by omega⟩, ⟨29, by omega⟩],
    [⟨21, by omega⟩, ⟨10, by omega⟩, ⟨31, by omega⟩]
  ]

theorem cactusC66_rhs_0_ge : (6 : Int) ≤ cactusC66.entropy (maskReg 2) :=
  packing_le_entropy cactusC66 (maskReg 2) rhsPack_0 (by decide)

def rhsPack_1 : List (List (Fin 32)) :=
  [
    [⟨12, by omega⟩, ⟨1, by omega⟩, ⟨2, by omega⟩, ⟨13, by omega⟩],
    [⟨14, by omega⟩, ⟨3, by omega⟩, ⟨24, by omega⟩],
    [⟨16, by omega⟩, ⟨5, by omega⟩, ⟨0, by omega⟩, ⟨11, by omega⟩],
    [⟨17, by omega⟩, ⟨6, by omega⟩, ⟨27, by omega⟩],
    [⟨19, by omega⟩, ⟨8, by omega⟩, ⟨29, by omega⟩],
    [⟨21, by omega⟩, ⟨10, by omega⟩, ⟨31, by omega⟩],
    [⟨22, by omega⟩, ⟨1, by omega⟩, ⟨0, by omega⟩, ⟨10, by omega⟩, ⟨9, by omega⟩, ⟨20, by omega⟩],
    [⟨23, by omega⟩, ⟨2, by omega⟩, ⟨3, by omega⟩, ⟨4, by omega⟩, ⟨25, by omega⟩],
    [⟨26, by omega⟩, ⟨5, by omega⟩, ⟨4, by omega⟩, ⟨15, by omega⟩],
    [⟨28, by omega⟩, ⟨7, by omega⟩, ⟨18, by omega⟩]
  ]

theorem cactusC66_rhs_1_ge : (10 : Int) ≤ cactusC66.entropy (maskReg 78) :=
  packing_le_entropy cactusC66 (maskReg 78) rhsPack_1 (by decide)

def rhsPack_2 : List (List (Fin 32)) :=
  [
    [⟨12, by omega⟩, ⟨1, by omega⟩, ⟨22, by omega⟩],
    [⟨14, by omega⟩, ⟨3, by omega⟩, ⟨24, by omega⟩],
    [⟨16, by omega⟩, ⟨5, by omega⟩, ⟨26, by omega⟩],
    [⟨17, by omega⟩, ⟨6, by omega⟩, ⟨7, by omega⟩, ⟨18, by omega⟩],
    [⟨19, by omega⟩, ⟨8, by omega⟩, ⟨29, by omega⟩],
    [⟨21, by omega⟩, ⟨10, by omega⟩, ⟨0, by omega⟩, ⟨11, by omega⟩],
    [⟨23, by omega⟩, ⟨2, by omega⟩, ⟨13, by omega⟩],
    [⟨27, by omega⟩, ⟨6, by omega⟩, ⟨0, by omega⟩, ⟨5, by omega⟩, ⟨4, by omega⟩, ⟨15, by omega⟩],
    [⟨28, by omega⟩, ⟨7, by omega⟩, ⟨8, by omega⟩, ⟨9, by omega⟩, ⟨30, by omega⟩],
    [⟨31, by omega⟩, ⟨10, by omega⟩, ⟨9, by omega⟩, ⟨20, by omega⟩]
  ]

theorem cactusC66_rhs_2_ge : (10 : Int) ≤ cactusC66.entropy (maskReg 114) :=
  packing_le_entropy cactusC66 (maskReg 114) rhsPack_2 (by decide)

def rhsPack_3 : List (List (Fin 32)) :=
  [
    [⟨12, by omega⟩, ⟨1, by omega⟩, ⟨2, by omega⟩, ⟨23, by omega⟩],
    [⟨14, by omega⟩, ⟨3, by omega⟩, ⟨24, by omega⟩],
    [⟨16, by omega⟩, ⟨5, by omega⟩, ⟨0, by omega⟩, ⟨11, by omega⟩],
    [⟨17, by omega⟩, ⟨6, by omega⟩, ⟨27, by omega⟩],
    [⟨19, by omega⟩, ⟨8, by omega⟩, ⟨29, by omega⟩],
    [⟨21, by omega⟩, ⟨10, by omega⟩, ⟨31, by omega⟩],
    [⟨22, by omega⟩, ⟨1, by omega⟩, ⟨0, by omega⟩, ⟨6, by omega⟩, ⟨7, by omega⟩, ⟨18, by omega⟩],
    [⟨25, by omega⟩, ⟨4, by omega⟩, ⟨15, by omega⟩],
    [⟨26, by omega⟩, ⟨5, by omega⟩, ⟨4, by omega⟩, ⟨3, by omega⟩, ⟨2, by omega⟩, ⟨13, by omega⟩],
    [⟨30, by omega⟩, ⟨9, by omega⟩, ⟨20, by omega⟩]
  ]

theorem cactusC66_rhs_3_ge : (10 : Int) ≤ cactusC66.entropy (maskReg 270) :=
  packing_le_entropy cactusC66 (maskReg 270) rhsPack_3 (by decide)

def rhsPack_4 : List (List (Fin 32)) :=
  [
    [⟨12, by omega⟩, ⟨1, by omega⟩, ⟨22, by omega⟩],
    [⟨14, by omega⟩, ⟨3, by omega⟩, ⟨24, by omega⟩],
    [⟨16, by omega⟩, ⟨5, by omega⟩, ⟨26, by omega⟩],
    [⟨17, by omega⟩, ⟨6, by omega⟩, ⟨7, by omega⟩, ⟨28, by omega⟩],
    [⟨19, by omega⟩, ⟨8, by omega⟩, ⟨29, by omega⟩],
    [⟨21, by omega⟩, ⟨10, by omega⟩, ⟨0, by omega⟩, ⟨11, by omega⟩],
    [⟨25, by omega⟩, ⟨4, by omega⟩, ⟨15, by omega⟩],
    [⟨27, by omega⟩, ⟨6, by omega⟩, ⟨0, by omega⟩, ⟨1, by omega⟩, ⟨2, by omega⟩, ⟨13, by omega⟩],
    [⟨30, by omega⟩, ⟨9, by omega⟩, ⟨20, by omega⟩],
    [⟨31, by omega⟩, ⟨10, by omega⟩, ⟨9, by omega⟩, ⟨8, by omega⟩, ⟨7, by omega⟩, ⟨18, by omega⟩]
  ]

theorem cactusC66_rhs_4_ge : (10 : Int) ≤ cactusC66.entropy (maskReg 306) :=
  packing_le_entropy cactusC66 (maskReg 306) rhsPack_4 (by decide)

def rhsPack_5 : List (List (Fin 32)) :=
  [
    [⟨12, by omega⟩, ⟨1, by omega⟩, ⟨2, by omega⟩, ⟨13, by omega⟩],
    [⟨14, by omega⟩, ⟨3, by omega⟩, ⟨24, by omega⟩],
    [⟨16, by omega⟩, ⟨5, by omega⟩, ⟨4, by omega⟩, ⟨25, by omega⟩],
    [⟨17, by omega⟩, ⟨6, by omega⟩, ⟨7, by omega⟩, ⟨18, by omega⟩],
    [⟨19, by omega⟩, ⟨8, by omega⟩, ⟨29, by omega⟩],
    [⟨21, by omega⟩, ⟨10, by omega⟩, ⟨9, by omega⟩, ⟨30, by omega⟩],
    [⟨22, by omega⟩, ⟨1, by omega⟩, ⟨0, by omega⟩, ⟨11, by omega⟩],
    [⟨23, by omega⟩, ⟨2, by omega⟩, ⟨3, by omega⟩, ⟨4, by omega⟩, ⟨15, by omega⟩],
    [⟨28, by omega⟩, ⟨7, by omega⟩, ⟨8, by omega⟩, ⟨9, by omega⟩, ⟨20, by omega⟩]
  ]

theorem cactusC66_rhs_5_ge : (9 : Int) ≤ cactusC66.entropy (maskReg 126) :=
  packing_le_entropy cactusC66 (maskReg 126) rhsPack_5 (by decide)

def rhsPack_6 : List (List (Fin 32)) :=
  [
    [⟨12, by omega⟩, ⟨1, by omega⟩, ⟨2, by omega⟩, ⟨23, by omega⟩],
    [⟨14, by omega⟩, ⟨3, by omega⟩, ⟨24, by omega⟩],
    [⟨16, by omega⟩, ⟨5, by omega⟩, ⟨4, by omega⟩, ⟨15, by omega⟩],
    [⟨17, by omega⟩, ⟨6, by omega⟩, ⟨7, by omega⟩, ⟨28, by omega⟩],
    [⟨19, by omega⟩, ⟨8, by omega⟩, ⟨29, by omega⟩],
    [⟨21, by omega⟩, ⟨10, by omega⟩, ⟨9, by omega⟩, ⟨20, by omega⟩],
    [⟨22, by omega⟩, ⟨1, by omega⟩, ⟨0, by omega⟩, ⟨11, by omega⟩],
    [⟨25, by omega⟩, ⟨4, by omega⟩, ⟨3, by omega⟩, ⟨2, by omega⟩, ⟨13, by omega⟩],
    [⟨30, by omega⟩, ⟨9, by omega⟩, ⟨8, by omega⟩, ⟨7, by omega⟩, ⟨18, by omega⟩]
  ]

theorem cactusC66_rhs_6_ge : (9 : Int) ≤ cactusC66.entropy (maskReg 318) :=
  packing_le_entropy cactusC66 (maskReg 318) rhsPack_6 (by decide)

def rhsPack_7 : List (List (Fin 32)) :=
  [
    [⟨11, by omega⟩, ⟨0, by omega⟩, ⟨1, by omega⟩, ⟨22, by omega⟩],
    [⟨13, by omega⟩, ⟨2, by omega⟩, ⟨3, by omega⟩, ⟨14, by omega⟩],
    [⟨15, by omega⟩, ⟨4, by omega⟩, ⟨25, by omega⟩],
    [⟨18, by omega⟩, ⟨7, by omega⟩, ⟨8, by omega⟩, ⟨19, by omega⟩],
    [⟨20, by omega⟩, ⟨9, by omega⟩, ⟨30, by omega⟩],
    [⟨23, by omega⟩, ⟨2, by omega⟩, ⟨1, by omega⟩, ⟨12, by omega⟩],
    [⟨24, by omega⟩, ⟨3, by omega⟩, ⟨4, by omega⟩, ⟨5, by omega⟩, ⟨16, by omega⟩],
    [⟨28, by omega⟩, ⟨7, by omega⟩, ⟨6, by omega⟩, ⟨17, by omega⟩]
  ]

theorem cactusC66_rhs_7_ge : (8 : Int) ≤ cactusC66.entropy (maskReg 193) :=
  packing_le_entropy cactusC66 (maskReg 193) rhsPack_7 (by decide)

def rhsPack_8 : List (List (Fin 32)) :=
  [
    [⟨12, by omega⟩, ⟨1, by omega⟩, ⟨0, by omega⟩, ⟨11, by omega⟩],
    [⟨14, by omega⟩, ⟨3, by omega⟩, ⟨4, by omega⟩, ⟨25, by omega⟩],
    [⟨16, by omega⟩, ⟨5, by omega⟩, ⟨4, by omega⟩, ⟨15, by omega⟩],
    [⟨17, by omega⟩, ⟨6, by omega⟩, ⟨7, by omega⟩, ⟨18, by omega⟩],
    [⟨19, by omega⟩, ⟨8, by omega⟩, ⟨29, by omega⟩],
    [⟨21, by omega⟩, ⟨10, by omega⟩, ⟨9, by omega⟩, ⟨30, by omega⟩],
    [⟨23, by omega⟩, ⟨2, by omega⟩, ⟨13, by omega⟩],
    [⟨28, by omega⟩, ⟨7, by omega⟩, ⟨8, by omega⟩, ⟨9, by omega⟩, ⟨20, by omega⟩]
  ]

theorem cactusC66_rhs_8_ge : (8 : Int) ≤ cactusC66.entropy (maskReg 254) :=
  packing_le_entropy cactusC66 (maskReg 254) rhsPack_8 (by decide)

def rhsPack_9 : List (List (Fin 32)) :=
  [
    [⟨11, by omega⟩, ⟨0, by omega⟩, ⟨1, by omega⟩, ⟨22, by omega⟩],
    [⟨13, by omega⟩, ⟨2, by omega⟩, ⟨23, by omega⟩],
    [⟨15, by omega⟩, ⟨4, by omega⟩, ⟨5, by omega⟩, ⟨16, by omega⟩],
    [⟨18, by omega⟩, ⟨7, by omega⟩, ⟨28, by omega⟩],
    [⟨20, by omega⟩, ⟨9, by omega⟩, ⟨10, by omega⟩, ⟨21, by omega⟩],
    [⟨24, by omega⟩, ⟨3, by omega⟩, ⟨14, by omega⟩],
    [⟨25, by omega⟩, ⟨4, by omega⟩, ⟨3, by omega⟩, ⟨2, by omega⟩, ⟨1, by omega⟩, ⟨12, by omega⟩],
    [⟨30, by omega⟩, ⟨9, by omega⟩, ⟨8, by omega⟩, ⟨19, by omega⟩]
  ]

theorem cactusC66_rhs_9_ge : (8 : Int) ≤ cactusC66.entropy (maskReg 385) :=
  packing_le_entropy cactusC66 (maskReg 385) rhsPack_9 (by decide)

def rhsPack_10 : List (List (Fin 32)) :=
  [
    [⟨12, by omega⟩, ⟨1, by omega⟩, ⟨2, by omega⟩, ⟨23, by omega⟩],
    [⟨14, by omega⟩, ⟨3, by omega⟩, ⟨2, by omega⟩, ⟨13, by omega⟩],
    [⟨17, by omega⟩, ⟨6, by omega⟩, ⟨7, by omega⟩, ⟨28, by omega⟩],
    [⟨19, by omega⟩, ⟨8, by omega⟩, ⟨29, by omega⟩],
    [⟨21, by omega⟩, ⟨10, by omega⟩, ⟨9, by omega⟩, ⟨20, by omega⟩],
    [⟨22, by omega⟩, ⟨1, by omega⟩, ⟨0, by omega⟩, ⟨11, by omega⟩],
    [⟨25, by omega⟩, ⟨4, by omega⟩, ⟨15, by omega⟩],
    [⟨30, by omega⟩, ⟨9, by omega⟩, ⟨8, by omega⟩, ⟨7, by omega⟩, ⟨18, by omega⟩]
  ]

theorem cactusC66_rhs_10_ge : (8 : Int) ≤ cactusC66.entropy (maskReg 446) :=
  packing_le_entropy cactusC66 (maskReg 446) rhsPack_10 (by decide)

def rhsPack_11 : List (List (Fin 32)) :=
  [
    [⟨12, by omega⟩, ⟨1, by omega⟩, ⟨22, by omega⟩],
    [⟨14, by omega⟩, ⟨3, by omega⟩, ⟨4, by omega⟩, ⟨25, by omega⟩],
    [⟨16, by omega⟩, ⟨5, by omega⟩, ⟨0, by omega⟩, ⟨11, by omega⟩],
    [⟨17, by omega⟩, ⟨6, by omega⟩, ⟨27, by omega⟩],
    [⟨19, by omega⟩, ⟨8, by omega⟩, ⟨29, by omega⟩],
    [⟨21, by omega⟩, ⟨10, by omega⟩, ⟨31, by omega⟩],
    [⟨23, by omega⟩, ⟨2, by omega⟩, ⟨13, by omega⟩],
    [⟨24, by omega⟩, ⟨3, by omega⟩, ⟨2, by omega⟩, ⟨1, by omega⟩, ⟨0, by omega⟩, ⟨10, by omega⟩, ⟨9, by omega⟩, ⟨20, by omega⟩],
    [⟨26, by omega⟩, ⟨5, by omega⟩, ⟨4, by omega⟩, ⟨15, by omega⟩],
    [⟨28, by omega⟩, ⟨7, by omega⟩, ⟨18, by omega⟩]
  ]

theorem cactusC66_rhs_11_ge : (10 : Int) ≤ cactusC66.entropy (maskReg 202) :=
  packing_le_entropy cactusC66 (maskReg 202) rhsPack_11 (by decide)

def rhsPack_12 : List (List (Fin 32)) :=
  [
    [⟨11, by omega⟩, ⟨0, by omega⟩, ⟨10, by omega⟩, ⟨21, by omega⟩],
    [⟨13, by omega⟩, ⟨2, by omega⟩, ⟨1, by omega⟩, ⟨12, by omega⟩],
    [⟨15, by omega⟩, ⟨4, by omega⟩, ⟨25, by omega⟩],
    [⟨18, by omega⟩, ⟨7, by omega⟩, ⟨8, by omega⟩, ⟨29, by omega⟩],
    [⟨20, by omega⟩, ⟨9, by omega⟩, ⟨30, by omega⟩],
    [⟨22, by omega⟩, ⟨1, by omega⟩, ⟨0, by omega⟩, ⟨6, by omega⟩, ⟨27, by omega⟩],
    [⟨24, by omega⟩, ⟨3, by omega⟩, ⟨14, by omega⟩],
    [⟨26, by omega⟩, ⟨5, by omega⟩, ⟨16, by omega⟩],
    [⟨28, by omega⟩, ⟨7, by omega⟩, ⟨6, by omega⟩, ⟨17, by omega⟩],
    [⟨31, by omega⟩, ⟨10, by omega⟩, ⟨9, by omega⟩, ⟨8, by omega⟩, ⟨19, by omega⟩]
  ]

theorem cactusC66_rhs_12_ge : (10 : Int) ≤ cactusC66.entropy (maskReg 237) :=
  packing_le_entropy cactusC66 (maskReg 237) rhsPack_12 (by decide)

def rhsPack_13 : List (List (Fin 32)) :=
  [
    [⟨12, by omega⟩, ⟨1, by omega⟩, ⟨2, by omega⟩, ⟨23, by omega⟩],
    [⟨14, by omega⟩, ⟨3, by omega⟩, ⟨4, by omega⟩, ⟨15, by omega⟩],
    [⟨16, by omega⟩, ⟨5, by omega⟩, ⟨26, by omega⟩],
    [⟨17, by omega⟩, ⟨6, by omega⟩, ⟨27, by omega⟩],
    [⟨19, by omega⟩, ⟨8, by omega⟩, ⟨29, by omega⟩],
    [⟨21, by omega⟩, ⟨10, by omega⟩, ⟨31, by omega⟩],
    [⟨22, by omega⟩, ⟨1, by omega⟩, ⟨0, by omega⟩, ⟨11, by omega⟩],
    [⟨24, by omega⟩, ⟨3, by omega⟩, ⟨2, by omega⟩, ⟨13, by omega⟩],
    [⟨25, by omega⟩, ⟨4, by omega⟩, ⟨5, by omega⟩, ⟨0, by omega⟩, ⟨6, by omega⟩, ⟨7, by omega⟩, ⟨18, by omega⟩],
    [⟨30, by omega⟩, ⟨9, by omega⟩, ⟨20, by omega⟩]
  ]

theorem cactusC66_rhs_13_ge : (10 : Int) ≤ cactusC66.entropy (maskReg 390) :=
  packing_le_entropy cactusC66 (maskReg 390) rhsPack_13 (by decide)

def rhsPack_14 : List (List (Fin 32)) :=
  [
    [⟨11, by omega⟩, ⟨0, by omega⟩, ⟨10, by omega⟩, ⟨31, by omega⟩],
    [⟨13, by omega⟩, ⟨2, by omega⟩, ⟨23, by omega⟩],
    [⟨15, by omega⟩, ⟨4, by omega⟩, ⟨5, by omega⟩, ⟨16, by omega⟩],
    [⟨18, by omega⟩, ⟨7, by omega⟩, ⟨28, by omega⟩],
    [⟨20, by omega⟩, ⟨9, by omega⟩, ⟨10, by omega⟩, ⟨21, by omega⟩],
    [⟨22, by omega⟩, ⟨1, by omega⟩, ⟨12, by omega⟩],
    [⟨24, by omega⟩, ⟨3, by omega⟩, ⟨14, by omega⟩],
    [⟨26, by omega⟩, ⟨5, by omega⟩, ⟨0, by omega⟩, ⟨6, by omega⟩, ⟨17, by omega⟩],
    [⟨27, by omega⟩, ⟨6, by omega⟩, ⟨7, by omega⟩, ⟨8, by omega⟩, ⟨29, by omega⟩],
    [⟨30, by omega⟩, ⟨9, by omega⟩, ⟨8, by omega⟩, ⟨19, by omega⟩]
  ]

theorem cactusC66_rhs_14_ge : (10 : Int) ≤ cactusC66.entropy (maskReg 413) :=
  packing_le_entropy cactusC66 (maskReg 413) rhsPack_14 (by decide)

def rhsPack_15 : List (List (Fin 32)) :=
  [
    [⟨11, by omega⟩, ⟨0, by omega⟩, ⟨5, by omega⟩, ⟨26, by omega⟩],
    [⟨13, by omega⟩, ⟨2, by omega⟩, ⟨3, by omega⟩, ⟨14, by omega⟩],
    [⟨15, by omega⟩, ⟨4, by omega⟩, ⟨25, by omega⟩],
    [⟨18, by omega⟩, ⟨7, by omega⟩, ⟨8, by omega⟩, ⟨19, by omega⟩],
    [⟨20, by omega⟩, ⟨9, by omega⟩, ⟨30, by omega⟩],
    [⟨23, by omega⟩, ⟨2, by omega⟩, ⟨1, by omega⟩, ⟨22, by omega⟩],
    [⟨24, by omega⟩, ⟨3, by omega⟩, ⟨4, by omega⟩, ⟨5, by omega⟩, ⟨16, by omega⟩],
    [⟨27, by omega⟩, ⟨6, by omega⟩, ⟨17, by omega⟩],
    [⟨28, by omega⟩, ⟨7, by omega⟩, ⟨6, by omega⟩, ⟨0, by omega⟩, ⟨1, by omega⟩, ⟨12, by omega⟩]
  ]

theorem cactusC66_rhs_15_ge : (9 : Int) ≤ cactusC66.entropy (maskReg 209) :=
  packing_le_entropy cactusC66 (maskReg 209) rhsPack_15 (by decide)

def rhsPack_16 : List (List (Fin 32)) :=
  [
    [⟨12, by omega⟩, ⟨1, by omega⟩, ⟨0, by omega⟩, ⟨11, by omega⟩],
    [⟨14, by omega⟩, ⟨3, by omega⟩, ⟨4, by omega⟩, ⟨25, by omega⟩],
    [⟨16, by omega⟩, ⟨5, by omega⟩, ⟨26, by omega⟩],
    [⟨17, by omega⟩, ⟨6, by omega⟩, ⟨7, by omega⟩, ⟨18, by omega⟩],
    [⟨19, by omega⟩, ⟨8, by omega⟩, ⟨29, by omega⟩],
    [⟨21, by omega⟩, ⟨10, by omega⟩, ⟨9, by omega⟩, ⟨30, by omega⟩],
    [⟨23, by omega⟩, ⟨2, by omega⟩, ⟨13, by omega⟩],
    [⟨27, by omega⟩, ⟨6, by omega⟩, ⟨0, by omega⟩, ⟨5, by omega⟩, ⟨4, by omega⟩, ⟨15, by omega⟩],
    [⟨28, by omega⟩, ⟨7, by omega⟩, ⟨8, by omega⟩, ⟨9, by omega⟩, ⟨20, by omega⟩]
  ]

theorem cactusC66_rhs_16_ge : (9 : Int) ≤ cactusC66.entropy (maskReg 246) :=
  packing_le_entropy cactusC66 (maskReg 246) rhsPack_16 (by decide)

def rhsPack_17 : List (List (Fin 32)) :=
  [
    [⟨11, by omega⟩, ⟨0, by omega⟩, ⟨5, by omega⟩, ⟨26, by omega⟩],
    [⟨13, by omega⟩, ⟨2, by omega⟩, ⟨23, by omega⟩],
    [⟨15, by omega⟩, ⟨4, by omega⟩, ⟨5, by omega⟩, ⟨16, by omega⟩],
    [⟨18, by omega⟩, ⟨7, by omega⟩, ⟨28, by omega⟩],
    [⟨20, by omega⟩, ⟨9, by omega⟩, ⟨10, by omega⟩, ⟨21, by omega⟩],
    [⟨24, by omega⟩, ⟨3, by omega⟩, ⟨14, by omega⟩],
    [⟨25, by omega⟩, ⟨4, by omega⟩, ⟨3, by omega⟩, ⟨2, by omega⟩, ⟨1, by omega⟩, ⟨22, by omega⟩],
    [⟨30, by omega⟩, ⟨9, by omega⟩, ⟨8, by omega⟩, ⟨19, by omega⟩],
    [⟨31, by omega⟩, ⟨10, by omega⟩, ⟨0, by omega⟩, ⟨1, by omega⟩, ⟨12, by omega⟩]
  ]

theorem cactusC66_rhs_17_ge : (9 : Int) ≤ cactusC66.entropy (maskReg 417) :=
  packing_le_entropy cactusC66 (maskReg 417) rhsPack_17 (by decide)

def rhsPack_18 : List (List (Fin 32)) :=
  [
    [⟨12, by omega⟩, ⟨1, by omega⟩, ⟨22, by omega⟩],
    [⟨14, by omega⟩, ⟨3, by omega⟩, ⟨2, by omega⟩, ⟨23, by omega⟩],
    [⟨16, by omega⟩, ⟨5, by omega⟩, ⟨0, by omega⟩, ⟨11, by omega⟩],
    [⟨17, by omega⟩, ⟨6, by omega⟩, ⟨7, by omega⟩, ⟨28, by omega⟩],
    [⟨19, by omega⟩, ⟨8, by omega⟩, ⟨29, by omega⟩],
    [⟨21, by omega⟩, ⟨10, by omega⟩, ⟨9, by omega⟩, ⟨20, by omega⟩],
    [⟨25, by omega⟩, ⟨4, by omega⟩, ⟨15, by omega⟩],
    [⟨27, by omega⟩, ⟨6, by omega⟩, ⟨0, by omega⟩, ⟨1, by omega⟩, ⟨2, by omega⟩, ⟨13, by omega⟩],
    [⟨30, by omega⟩, ⟨9, by omega⟩, ⟨8, by omega⟩, ⟨7, by omega⟩, ⟨18, by omega⟩]
  ]

theorem cactusC66_rhs_18_ge : (9 : Int) ≤ cactusC66.entropy (maskReg 442) :=
  packing_le_entropy cactusC66 (maskReg 442) rhsPack_18 (by decide)

def rhsPack_19 : List (List (Fin 32)) :=
  [
    [⟨11, by omega⟩, ⟨0, by omega⟩, ⟨10, by omega⟩, ⟨21, by omega⟩],
    [⟨13, by omega⟩, ⟨2, by omega⟩, ⟨3, by omega⟩, ⟨14, by omega⟩],
    [⟨15, by omega⟩, ⟨4, by omega⟩, ⟨25, by omega⟩],
    [⟨18, by omega⟩, ⟨7, by omega⟩, ⟨8, by omega⟩, ⟨19, by omega⟩],
    [⟨20, by omega⟩, ⟨9, by omega⟩, ⟨30, by omega⟩],
    [⟨22, by omega⟩, ⟨1, by omega⟩, ⟨12, by omega⟩],
    [⟨23, by omega⟩, ⟨2, by omega⟩, ⟨1, by omega⟩, ⟨0, by omega⟩, ⟨5, by omega⟩, ⟨26, by omega⟩],
    [⟨24, by omega⟩, ⟨3, by omega⟩, ⟨4, by omega⟩, ⟨5, by omega⟩, ⟨16, by omega⟩],
    [⟨27, by omega⟩, ⟨6, by omega⟩, ⟨17, by omega⟩]
  ]

theorem cactusC66_rhs_19_ge : (9 : Int) ≤ cactusC66.entropy (maskReg 213) :=
  packing_le_entropy cactusC66 (maskReg 213) rhsPack_19 (by decide)

def rhsPack_20 : List (List (Fin 32)) :=
  [
    [⟨12, by omega⟩, ⟨1, by omega⟩, ⟨0, by omega⟩, ⟨11, by omega⟩],
    [⟨14, by omega⟩, ⟨3, by omega⟩, ⟨4, by omega⟩, ⟨25, by omega⟩],
    [⟨16, by omega⟩, ⟨5, by omega⟩, ⟨26, by omega⟩],
    [⟨17, by omega⟩, ⟨6, by omega⟩, ⟨7, by omega⟩, ⟨18, by omega⟩],
    [⟨19, by omega⟩, ⟨8, by omega⟩, ⟨29, by omega⟩],
    [⟨21, by omega⟩, ⟨10, by omega⟩, ⟨31, by omega⟩],
    [⟨23, by omega⟩, ⟨2, by omega⟩, ⟨13, by omega⟩],
    [⟨27, by omega⟩, ⟨6, by omega⟩, ⟨0, by omega⟩, ⟨5, by omega⟩, ⟨4, by omega⟩, ⟨15, by omega⟩],
    [⟨28, by omega⟩, ⟨7, by omega⟩, ⟨8, by omega⟩, ⟨9, by omega⟩, ⟨20, by omega⟩]
  ]

theorem cactusC66_rhs_20_ge : (9 : Int) ≤ cactusC66.entropy (maskReg 214) :=
  packing_le_entropy cactusC66 (maskReg 214) rhsPack_20 (by decide)

def rhsPack_21 : List (List (Fin 32)) :=
  [
    [⟨11, by omega⟩, ⟨0, by omega⟩, ⟨6, by omega⟩, ⟨17, by omega⟩],
    [⟨13, by omega⟩, ⟨2, by omega⟩, ⟨23, by omega⟩],
    [⟨15, by omega⟩, ⟨4, by omega⟩, ⟨5, by omega⟩, ⟨16, by omega⟩],
    [⟨18, by omega⟩, ⟨7, by omega⟩, ⟨28, by omega⟩],
    [⟨20, by omega⟩, ⟨9, by omega⟩, ⟨8, by omega⟩, ⟨19, by omega⟩],
    [⟨24, by omega⟩, ⟨3, by omega⟩, ⟨14, by omega⟩],
    [⟨25, by omega⟩, ⟨4, by omega⟩, ⟨3, by omega⟩, ⟨2, by omega⟩, ⟨1, by omega⟩, ⟨22, by omega⟩],
    [⟨26, by omega⟩, ⟨5, by omega⟩, ⟨0, by omega⟩, ⟨1, by omega⟩, ⟨12, by omega⟩],
    [⟨31, by omega⟩, ⟨10, by omega⟩, ⟨21, by omega⟩]
  ]

theorem cactusC66_rhs_21_ge : (9 : Int) ≤ cactusC66.entropy (maskReg 425) :=
  packing_le_entropy cactusC66 (maskReg 425) rhsPack_21 (by decide)

def rhsPack_22 : List (List (Fin 32)) :=
  [
    [⟨12, by omega⟩, ⟨1, by omega⟩, ⟨22, by omega⟩],
    [⟨14, by omega⟩, ⟨3, by omega⟩, ⟨2, by omega⟩, ⟨23, by omega⟩],
    [⟨16, by omega⟩, ⟨5, by omega⟩, ⟨0, by omega⟩, ⟨11, by omega⟩],
    [⟨17, by omega⟩, ⟨6, by omega⟩, ⟨27, by omega⟩],
    [⟨19, by omega⟩, ⟨8, by omega⟩, ⟨29, by omega⟩],
    [⟨21, by omega⟩, ⟨10, by omega⟩, ⟨0, by omega⟩, ⟨1, by omega⟩, ⟨2, by omega⟩, ⟨13, by omega⟩],
    [⟨25, by omega⟩, ⟨4, by omega⟩, ⟨15, by omega⟩],
    [⟨30, by omega⟩, ⟨9, by omega⟩, ⟨20, by omega⟩],
    [⟨31, by omega⟩, ⟨10, by omega⟩, ⟨9, by omega⟩, ⟨8, by omega⟩, ⟨7, by omega⟩, ⟨18, by omega⟩]
  ]

theorem cactusC66_rhs_22_ge : (9 : Int) ≤ cactusC66.entropy (maskReg 426) :=
  packing_le_entropy cactusC66 (maskReg 426) rhsPack_22 (by decide)

def rhsPack_23 : List (List (Fin 32)) :=
  [
    [⟨12, by omega⟩, ⟨1, by omega⟩, ⟨22, by omega⟩],
    [⟨14, by omega⟩, ⟨3, by omega⟩, ⟨4, by omega⟩, ⟨25, by omega⟩],
    [⟨16, by omega⟩, ⟨5, by omega⟩, ⟨26, by omega⟩],
    [⟨17, by omega⟩, ⟨6, by omega⟩, ⟨27, by omega⟩],
    [⟨19, by omega⟩, ⟨8, by omega⟩, ⟨29, by omega⟩],
    [⟨21, by omega⟩, ⟨10, by omega⟩, ⟨0, by omega⟩, ⟨11, by omega⟩],
    [⟨23, by omega⟩, ⟨2, by omega⟩, ⟨13, by omega⟩],
    [⟨24, by omega⟩, ⟨3, by omega⟩, ⟨2, by omega⟩, ⟨1, by omega⟩, ⟨0, by omega⟩, ⟨5, by omega⟩, ⟨4, by omega⟩, ⟨15, by omega⟩],
    [⟨28, by omega⟩, ⟨7, by omega⟩, ⟨18, by omega⟩],
    [⟨31, by omega⟩, ⟨10, by omega⟩, ⟨9, by omega⟩, ⟨20, by omega⟩]
  ]

theorem cactusC66_rhs_23_ge : (10 : Int) ≤ cactusC66.entropy (maskReg 226) :=
  packing_le_entropy cactusC66 (maskReg 226) rhsPack_23 (by decide)

def rhsPack_24 : List (List (Fin 32)) :=
  [
    [⟨11, by omega⟩, ⟨0, by omega⟩, ⟨10, by omega⟩, ⟨21, by omega⟩],
    [⟨13, by omega⟩, ⟨2, by omega⟩, ⟨1, by omega⟩, ⟨22, by omega⟩],
    [⟨15, by omega⟩, ⟨4, by omega⟩, ⟨25, by omega⟩],
    [⟨18, by omega⟩, ⟨7, by omega⟩, ⟨8, by omega⟩, ⟨29, by omega⟩],
    [⟨20, by omega⟩, ⟨9, by omega⟩, ⟨30, by omega⟩],
    [⟨24, by omega⟩, ⟨3, by omega⟩, ⟨14, by omega⟩],
    [⟨26, by omega⟩, ⟨5, by omega⟩, ⟨16, by omega⟩],
    [⟨27, by omega⟩, ⟨6, by omega⟩, ⟨17, by omega⟩],
    [⟨28, by omega⟩, ⟨7, by omega⟩, ⟨6, by omega⟩, ⟨0, by omega⟩, ⟨1, by omega⟩, ⟨12, by omega⟩],
    [⟨31, by omega⟩, ⟨10, by omega⟩, ⟨9, by omega⟩, ⟨8, by omega⟩, ⟨19, by omega⟩]
  ]

theorem cactusC66_rhs_24_ge : (10 : Int) ≤ cactusC66.entropy (maskReg 249) :=
  packing_le_entropy cactusC66 (maskReg 249) rhsPack_24 (by decide)

def rhsPack_25 : List (List (Fin 32)) :=
  [
    [⟨12, by omega⟩, ⟨1, by omega⟩, ⟨22, by omega⟩],
    [⟨14, by omega⟩, ⟨3, by omega⟩, ⟨4, by omega⟩, ⟨15, by omega⟩],
    [⟨16, by omega⟩, ⟨5, by omega⟩, ⟨26, by omega⟩],
    [⟨17, by omega⟩, ⟨6, by omega⟩, ⟨7, by omega⟩, ⟨18, by omega⟩],
    [⟨19, by omega⟩, ⟨8, by omega⟩, ⟨29, by omega⟩],
    [⟨21, by omega⟩, ⟨10, by omega⟩, ⟨31, by omega⟩],
    [⟨24, by omega⟩, ⟨3, by omega⟩, ⟨2, by omega⟩, ⟨23, by omega⟩],
    [⟨25, by omega⟩, ⟨4, by omega⟩, ⟨5, by omega⟩, ⟨0, by omega⟩, ⟨11, by omega⟩],
    [⟨27, by omega⟩, ⟨6, by omega⟩, ⟨0, by omega⟩, ⟨1, by omega⟩, ⟨2, by omega⟩, ⟨13, by omega⟩],
    [⟨30, by omega⟩, ⟨9, by omega⟩, ⟨20, by omega⟩]
  ]

theorem cactusC66_rhs_25_ge : (10 : Int) ≤ cactusC66.entropy (maskReg 402) :=
  packing_le_entropy cactusC66 (maskReg 402) rhsPack_25 (by decide)

def rhsPack_26 : List (List (Fin 32)) :=
  [
    [⟨11, by omega⟩, ⟨0, by omega⟩, ⟨6, by omega⟩, ⟨17, by omega⟩],
    [⟨13, by omega⟩, ⟨2, by omega⟩, ⟨23, by omega⟩],
    [⟨15, by omega⟩, ⟨4, by omega⟩, ⟨5, by omega⟩, ⟨26, by omega⟩],
    [⟨18, by omega⟩, ⟨7, by omega⟩, ⟨28, by omega⟩],
    [⟨20, by omega⟩, ⟨9, by omega⟩, ⟨10, by omega⟩, ⟨21, by omega⟩],
    [⟨22, by omega⟩, ⟨1, by omega⟩, ⟨12, by omega⟩],
    [⟨24, by omega⟩, ⟨3, by omega⟩, ⟨14, by omega⟩],
    [⟨27, by omega⟩, ⟨6, by omega⟩, ⟨7, by omega⟩, ⟨8, by omega⟩, ⟨29, by omega⟩],
    [⟨30, by omega⟩, ⟨9, by omega⟩, ⟨8, by omega⟩, ⟨19, by omega⟩],
    [⟨31, by omega⟩, ⟨10, by omega⟩, ⟨0, by omega⟩, ⟨5, by omega⟩, ⟨16, by omega⟩]
  ]

theorem cactusC66_rhs_26_ge : (10 : Int) ≤ cactusC66.entropy (maskReg 437) :=
  packing_le_entropy cactusC66 (maskReg 437) rhsPack_26 (by decide)

def pack_A : List (List (Fin 32)) :=
  [
    [⟨11, by omega⟩, ⟨0, by omega⟩, ⟨1, by omega⟩, ⟨12, by omega⟩],
    [⟨13, by omega⟩, ⟨2, by omega⟩, ⟨23, by omega⟩],
    [⟨15, by omega⟩, ⟨4, by omega⟩, ⟨25, by omega⟩],
    [⟨18, by omega⟩, ⟨7, by omega⟩, ⟨28, by omega⟩],
    [⟨20, by omega⟩, ⟨9, by omega⟩, ⟨30, by omega⟩]
  ]

def pack_B : List (List (Fin 32)) :=
  [
    [⟨12, by omega⟩, ⟨1, by omega⟩, ⟨22, by omega⟩],
    [⟨14, by omega⟩, ⟨3, by omega⟩, ⟨24, by omega⟩],
    [⟨16, by omega⟩, ⟨5, by omega⟩, ⟨26, by omega⟩],
    [⟨17, by omega⟩, ⟨6, by omega⟩, ⟨27, by omega⟩],
    [⟨19, by omega⟩, ⟨8, by omega⟩, ⟨29, by omega⟩],
    [⟨21, by omega⟩, ⟨10, by omega⟩, ⟨31, by omega⟩]
  ]

theorem cactusC66_A_ge : (5 : Int) ≤ cactusC66.entropy (maskReg 1) :=
  packing_le_entropy cactusC66 (maskReg 1) pack_A (by decide)

theorem cactusC66_B_ge : (6 : Int) ≤ cactusC66.entropy (maskReg 2) :=
  packing_le_entropy cactusC66 (maskReg 2) pack_B (by decide)


/-- THEOREM 3C (Strictly Positive Mutual Information `I(A : B) ≥ 1` on `cactusC66`): -/
theorem cactusC66_IAB_pos :
    1 ≤ cactusC66.entropy (maskReg 1) + cactusC66.entropy (maskReg 2) - cactusC66.entropy (maskReg 3) := by
  have hA := cactusC66_A_ge
  have hB := cactusC66_B_ge
  have hAB := cactusC66_ab_le
  omega

/-- THEOREM 3D (Exact Saturation `⟨s(C₆ ∨ C₆), cactusIneq⟩ = 0`): -/
theorem cactusC66_saturates_cactusIneq :
    evalIneq cactusIneq cactusC66.entropy = 0 := by
  have hge := cactusIneq_valid 32 cactusC66

  have hl0 := cactusC66_lhs_0_le
  have hl1 := cactusC66_lhs_1_le
  have hl2 := cactusC66_lhs_2_le
  have hl3 := cactusC66_lhs_3_le
  have hl4 := cactusC66_lhs_4_le
  have hr0 := cactusC66_rhs_0_ge
  have hr1 := cactusC66_rhs_1_ge
  have hr2 := cactusC66_rhs_2_ge
  have hr3 := cactusC66_rhs_3_ge
  have hr4 := cactusC66_rhs_4_ge
  have hr5 := cactusC66_rhs_5_ge
  have hr6 := cactusC66_rhs_6_ge
  have hr7 := cactusC66_rhs_7_ge
  have hr8 := cactusC66_rhs_8_ge
  have hr9 := cactusC66_rhs_9_ge
  have hr10 := cactusC66_rhs_10_ge
  have hr11 := cactusC66_rhs_11_ge
  have hr12 := cactusC66_rhs_12_ge
  have hr13 := cactusC66_rhs_13_ge
  have hr14 := cactusC66_rhs_14_ge
  have hr15 := cactusC66_rhs_15_ge
  have hr16 := cactusC66_rhs_16_ge
  have hr17 := cactusC66_rhs_17_ge
  have hr18 := cactusC66_rhs_18_ge
  have hr19 := cactusC66_rhs_19_ge
  have hr20 := cactusC66_rhs_20_ge
  have hr21 := cactusC66_rhs_21_ge
  have hr22 := cactusC66_rhs_22_ge
  have hr23 := cactusC66_rhs_23_ge
  have hr24 := cactusC66_rhs_24_ge
  have hr25 := cactusC66_rhs_25_ge
  have hr26 := cactusC66_rhs_26_ge
  simp only [evalIneq, cactusIneq, List.foldr_cons, List.foldr_nil] at hge ⊢
  omega

/-! ### 13.7 Grand Converse Theorem: Global Non-Bell-Extractability in `HEC₉` -/

/-- Weighted conic combination of entropy vectors of an arbitrary finite list of holographic graphs
    (of arbitrary vertex counts `n_k`!). -/
noncomputable def conicGraphSum (terms : List (Int × Σ n : Nat, WeightedGraph n 10))
    (S : Fin 10 → Bool) : Int :=
  terms.foldr (fun (coef, ⟨_, H⟩) acc => coef * H.entropy S + acc) 0

theorem evalIneq_conicGraphSum_nonneg
    (terms : List (Int × Σ n : Nat, WeightedGraph n 10))
    (hcoef : ∀ t ∈ terms, 0 ≤ t.1) :
    0 ≤ evalIneq cactusIneq (conicGraphSum terms) := by
  induction terms with
  | nil =>
    have h0 : conicGraphSum [] = fun _ => 0 := rfl
    rw [h0, evalIneq_zero]
    omega
  | cons hd tl ih =>
    rcases hd with ⟨c, ⟨nH, H⟩⟩
    have hsplit : conicGraphSum ((c, ⟨nH, H⟩) :: tl) =
                  (fun S => c * H.entropy S + conicGraphSum tl S) := rfl
    rw [hsplit, evalIneq_add, evalIneq_mul]
    have hc : 0 ≤ c := hcoef (c, ⟨nH, H⟩) (List.mem_cons_self ..)
    have hH : 0 ≤ evalIneq cactusIneq H.entropy := cactusIneq_valid nH H
    have hprod : 0 ≤ c * evalIneq cactusIneq H.entropy := Int.mul_nonneg hc hH
    have htl := ih (fun t ht => hcoef t (List.mem_cons_of_mem _ ht))
    omega

/-- THEOREM 3 (SHARP GLOBAL CONVERSE AT `b₁ = 2` INSIDE PURE UNIT-WEIGHT CACTUS GRAPHS):
    The pure unit-weight `C₆ ∨ C₆` bouquet cactus `cactusC66` (`b₁(bulk) = 2`, `I(A : B) ≥ 1`,
    zero splitters, no `K₄ - e`, `K₄`, or `K₂,₃` minor) is **globally non-Bell-extractable** in `HEC₉`:
    for ANY positive integers `M > 0`, `τ > 0` and ANY finite list of holographic graphs `H_k`
    (of arbitrary vertex counts `n_k`!) with non-negative weights `c_k ≥ 0`,
      `M · s(cactusC66) ≠ τ · b_AB + ∑_k c_k · s(H_k)`. -/
theorem cactusC66_globally_non_bell_extractable
    (M τ : Int) (_hM : 0 < M) (hτ : 0 < τ)
    (terms : List (Int × Σ n : Nat, WeightedGraph n 10))
    (hcoef : ∀ t ∈ terms, 0 ≤ t.1) :
    ¬ (∀ S : Fin 10 → Bool,
        M * cactusC66.entropy S =
          τ * bellVec ⟨0, by omega⟩ ⟨1, by omega⟩ S + conicGraphSum terms S) := by
  intro heq
  have hfun : (fun S => M * cactusC66.entropy S) =
              (fun S => τ * bellVec ⟨0, by omega⟩ ⟨1, by omega⟩ S + conicGraphSum terms S) :=
    funext heq
  have hL : evalIneq cactusIneq (fun S => M * cactusC66.entropy S) = 0 := by
    rw [evalIneq_mul, cactusC66_saturates_cactusIneq]; omega
  have hR : evalIneq cactusIneq (fun S => τ * bellVec ⟨0, by omega⟩ ⟨1, by omega⟩ S + conicGraphSum terms S) =
            τ * 4 + evalIneq cactusIneq (conicGraphSum terms) := by
    rw [evalIneq_add, evalIneq_mul, cactusIneq_non_superbalanced]
  have hrest := evalIneq_conicGraphSum_nonneg terms hcoef
  rw [hfun] at hL
  rw [hR] at hL
  omega

end CactusGlobalNBE

#print axioms CactusGlobalNBE.cactusC66_full_pure_cactus
#print axioms CactusGlobalNBE.cactusC66_emin_ab_circuit_rank
#print axioms CactusGlobalNBE.cactusC66_isMinimalMinCut_AB
#print axioms CactusGlobalNBE.cactusIneq_valid
#print axioms CactusGlobalNBE.cactusIneq_non_superbalanced
#print axioms CactusGlobalNBE.cactusC66_saturates_cactusIneq
#print axioms CactusGlobalNBE.cactusC66_IAB_pos
#print axioms CactusGlobalNBE.cactusC66_globally_non_bell_extractable
