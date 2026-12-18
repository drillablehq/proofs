import Mathlib.Tactic.Sat.FromLRAT
import Mathlib.Combinatorics.SimpleGraph.Clique

namespace BicirculantBridge

/-! ## Canonical bicirculant shift and two-cycle automorphism definition (generic in m) -/

/-- Canonical shift `σ_m` on `Fin (2 * m)`: rotates `0..m-1` by `+1 mod m` and `m..2m-1` by `+1 mod m`. -/
def canonShiftFn (m : Nat) (x : Fin (2 * m)) : Fin (2 * m) :=
  if h : x.val < m then
    ⟨(x.val + 1) % m, by
      have hm : 0 < m := Nat.lt_of_le_of_lt (Nat.zero_le _) h
      have := Nat.mod_lt (x.val + 1) hm
      omega⟩
  else
    ⟨m + (x.val - m + 1) % m, by
      have hm : 0 < m := by omega
      have := Nat.mod_lt (x.val - m + 1) hm
      omega⟩

/-- Inverse of `canonShiftFn m`. -/
def canonShiftInvFn (m : Nat) (x : Fin (2 * m)) : Fin (2 * m) :=
  if h : x.val < m then
    ⟨(x.val + m - 1) % m, by
      have hm : 0 < m := Nat.lt_of_le_of_lt (Nat.zero_le _) h
      have := Nat.mod_lt (x.val + m - 1) hm
      omega⟩
  else
    ⟨m + (x.val - m + m - 1) % m, by
      have hm : 0 < m := by omega
      have := Nat.mod_lt (x.val - m + m - 1) hm
      omega⟩

private theorem mod_add_one_sub_one (x m : Nat) (hx : x < m) :
    ((x + 1) % m + m - 1) % m = x := by
  by_cases h1 : x + 1 < m
  · rw [Nat.mod_eq_of_lt h1]
    have : x + 1 + m - 1 = x + m := by omega
    rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt hx]
  · have hxm : x + 1 = m := by omega
    rw [hxm, Nat.mod_self, Nat.zero_add]
    have h2 : m - 1 < m := by omega
    rw [Nat.mod_eq_of_lt h2]
    omega

private theorem mod_sub_one_add_one (x m : Nat) (hx : x < m) :
    ((x + m - 1) % m + 1) % m = x := by
  by_cases hx0 : x = 0
  · subst hx0
    have hm : 0 < m := hx
    have h1 : 0 + m - 1 = m - 1 := by omega
    rw [h1, Nat.mod_eq_of_lt (by omega : m - 1 < m)]
    have h2 : m - 1 + 1 = m := by omega
    rw [h2, Nat.mod_self]
  · have h1 : x + m - 1 = (x - 1) + m := by omega
    rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega : x - 1 < m)]
    have h2 : x - 1 + 1 = x := by omega
    rw [h2, Nat.mod_eq_of_lt hx]

def canonShiftEquiv (m : Nat) : Equiv.Perm (Fin (2 * m)) where
  toFun := canonShiftFn m
  invFun := canonShiftInvFn m
  left_inv x := by
    apply Fin.ext
    unfold canonShiftInvFn canonShiftFn
    by_cases h : x.val < m
    · have hm : 0 < m := by omega
      have hlt : (x.val + 1) % m < m := Nat.mod_lt _ hm
      simp [h, hlt, mod_add_one_sub_one x.val m h]
    · have hm : 0 < m := by omega
      have hlt : (x.val - m + 1) % m < m := Nat.mod_lt _ hm
      have hge : ¬ (m + (x.val - m + 1) % m < m) := by omega
      have hsub : m + (x.val - m + 1) % m - m = (x.val - m + 1) % m := by omega
      simp only [h, ↓reduceDIte, hge, hsub]
      have := mod_add_one_sub_one (x.val - m) m (by omega)
      omega
  right_inv x := by
    apply Fin.ext
    unfold canonShiftInvFn canonShiftFn
    by_cases h : x.val < m
    · have hm : 0 < m := by omega
      have hlt : (x.val + m - 1) % m < m := Nat.mod_lt _ hm
      simp [h, hlt, mod_sub_one_add_one x.val m h]
    · have hm : 0 < m := by omega
      have hlt : (x.val - m + m - 1) % m < m := Nat.mod_lt _ hm
      have hge : ¬ (m + (x.val - m + m - 1) % m < m) := by omega
      have hsub : m + (x.val - m + m - 1) % m - m = (x.val - m + m - 1) % m := by omega
      simp only [h, ↓reduceDIte, hge, hsub]
      have := mod_sub_one_add_one (x.val - m) m (by omega)
      omega

/-- Graph automorphism predicate. -/
def IsAut {V : Type*} (G : SimpleGraph V) (σ : Equiv.Perm V) : Prop :=
  ∀ u v, G.Adj (σ u) (σ v) ↔ G.Adj u v

/-- A permutation on `Fin (2 * m)` has cycle type `[m, m]` (two disjoint `m`-cycles). -/
def HasTwoCycles (m : Nat) (σ : Equiv.Perm (Fin (2 * m))) : Prop :=
  ∃ (a b : Fin (2 * m)),
    (∀ i j : Fin m, (σ^[i.val]) a = (σ^[j.val]) a → i = j) ∧
    (∀ i j : Fin m, (σ^[i.val]) b = (σ^[j.val]) b → i = j) ∧
    (∀ i j : Fin m, (σ^[i.val]) a ≠ (σ^[j.val]) b) ∧
    (σ^[m]) a = a ∧ (σ^[m]) b = b

/-- `G` has no independent set of cardinality `k`. -/
def NoIndSet {V : Type*} (G : SimpleGraph V) (k : Nat) : Prop :=
  ∀ s : Finset V, ¬ G.IsNIndepSet k s

/-! ## Generic Lemma (L1): Conjugation WLOG to canonical bicirculant shift -/

theorem canonShift_iterate_lt {m : Nat} (t : Nat) (x : Fin (2 * m)) (hx : x.val < m) :
    (((canonShiftEquiv m)^[t]) x).val = (x.val + t) % m := by
  induction t with
  | zero =>
    simp [Nat.mod_eq_of_lt hx]
  | succ t ih =>
    rw [Function.iterate_succ_apply']
    have hm : 0 < m := by omega
    have hlt : (((canonShiftEquiv m)^[t]) x).val < m := by
      rw [ih]; exact Nat.mod_lt _ hm
    change (canonShiftFn m (((canonShiftEquiv m)^[t]) x)).val = (x.val + (t + 1)) % m
    unfold canonShiftFn
    rw [dite_eq_left_of_eq_true (eq_true hlt)]
    dsimp only
    rw [ih, Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
    congr 1

theorem canonShift_iterate_ge {m : Nat} (t : Nat) (x : Fin (2 * m)) (hx : m ≤ x.val) :
    (((canonShiftEquiv m)^[t]) x).val = m + (x.val - m + t) % m := by
  induction t with
  | zero =>
    have hlt : x.val - m < m := by omega
    simp [Nat.mod_eq_of_lt hlt]
    omega
  | succ t ih =>
    rw [Function.iterate_succ_apply']
    have hm : 0 < m := by omega
    have hge : ¬ ((((canonShiftEquiv m)^[t]) x).val < m) := by
      rw [ih]; omega
    change (canonShiftFn m (((canonShiftEquiv m)^[t]) x)).val = m + (x.val - m + (t + 1)) % m
    unfold canonShiftFn
    rw [dite_eq_right_of_eq_false (eq_false hge)]
    dsimp only
    rw [ih]
    have hsub : m + (x.val - m + t) % m - m = (x.val - m + t) % m := by omega
    rw [hsub]
    congr 1
    rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
    congr 1

theorem IsAut.iterate {V : Type*} {G : SimpleGraph V} {σ : Equiv.Perm V}
    (haut : IsAut G σ) (t : Nat) (u v : V) :
    G.Adj ((σ^[t]) u) ((σ^[t]) v) ↔ G.Adj u v := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', haut, ih]

theorem canonShift_hasTwoCycles {m : Nat} (hm : 0 < m) :
    HasTwoCycles m (canonShiftEquiv m) := by
  refine ⟨⟨0, by omega⟩, ⟨m, by omega⟩, ?_, ?_, ?_, ?_, ?_⟩
  · intro i j hij
    have h1 := congrArg Fin.val hij
    rw [canonShift_iterate_lt i.val _ hm, canonShift_iterate_lt j.val _ hm] at h1
    simp [Nat.mod_eq_of_lt i.isLt, Nat.mod_eq_of_lt j.isLt] at h1
    exact Fin.ext h1
  · intro i j hij
    have h1 := congrArg Fin.val hij
    rw [canonShift_iterate_ge i.val _ (Nat.le_refl m), canonShift_iterate_ge j.val _ (Nat.le_refl m)] at h1
    simp [Nat.mod_eq_of_lt i.isLt, Nat.mod_eq_of_lt j.isLt] at h1
    exact Fin.ext h1
  · intro i j hij
    have h1 := congrArg Fin.val hij
    rw [canonShift_iterate_lt i.val _ hm, canonShift_iterate_ge j.val _ (Nat.le_refl m)] at h1
    dsimp only at h1
    have hlt : (0 + i.val) % m < m := Nat.mod_lt _ hm
    omega
  · apply Fin.ext
    rw [canonShift_iterate_lt m _ hm]
    simp
  · apply Fin.ext
    rw [canonShift_iterate_ge m _ (Nat.le_refl m)]
    simp

/-- **Generic Lemma (L1)**: Any graph on `Fin (2 * m)` with an automorphism of cycle type `[m, m]`
    is isomorphic to a graph invariant under `canonShiftEquiv m`, preserving `CliqueFree 3` and `NoIndSet k`. -/
theorem L1_conjugation_wlog {m k : Nat} (G : SimpleGraph (Fin (2 * m)))
    (hcf : G.CliqueFree 3) (hind : NoIndSet G k)
    (σ : Equiv.Perm (Fin (2 * m))) (haut : IsAut G σ) (hcyc : HasTwoCycles m σ) :
    ∃ G' : SimpleGraph (Fin (2 * m)),
      IsAut G' (canonShiftEquiv m) ∧ G'.CliqueFree 3 ∧ NoIndSet G' k := by
  rcases hcyc with ⟨a, b, ha_inj, hb_inj, hab_disj, ha_m, hb_m⟩
  let φ : Fin (2 * m) → Fin (2 * m) := fun x =>
    if x.val < m then (σ^[x.val]) a else (σ^[x.val - m]) b
  have hφ_inj : Function.Injective φ := by
    intro x y hxy
    dsimp only [φ] at hxy
    by_cases hx : x.val < m <;> by_cases hy : y.val < m
    · simp only [hx, hy, ↓reduceIte] at hxy
      have hfin : (⟨x.val, hx⟩ : Fin m) = ⟨y.val, hy⟩ := ha_inj ⟨x.val, hx⟩ ⟨y.val, hy⟩ hxy
      have hval : x.val = y.val := congrArg (fun z : Fin m => z.val) hfin
      exact Fin.ext hval
    · simp only [hx, hy, ↓reduceIte] at hxy
      exact False.elim (hab_disj ⟨x.val, hx⟩ ⟨y.val - m, by omega⟩ hxy)
    · simp only [hx, hy, ↓reduceIte] at hxy
      exact False.elim (hab_disj ⟨y.val, hy⟩ ⟨x.val - m, by omega⟩ hxy.symm)
    · simp only [hx, hy, ↓reduceIte] at hxy
      have hfin : (⟨x.val - m, by omega⟩ : Fin m) = ⟨y.val - m, by omega⟩ :=
        hb_inj ⟨x.val - m, by omega⟩ ⟨y.val - m, by omega⟩ hxy
      have hval : x.val - m = y.val - m := congrArg Fin.val hfin
      exact Fin.ext (by omega)
  let e : Equiv.Perm (Fin (2 * m)) := Equiv.ofBijective φ (Finite.injective_iff_bijective.mp hφ_inj)
  have he_comm : ∀ x : Fin (2 * m), e (canonShiftEquiv m x) = σ (e x) := by
    intro x
    change φ (canonShiftFn m x) = σ (φ x)
    dsimp only [φ, canonShiftFn]
    by_cases hx : x.val < m
    · have hm : 0 < m := by omega
      have hlt : (x.val + 1) % m < m := Nat.mod_lt _ hm
      simp only [hx, ↓reduceDIte, hlt, ↓reduceIte]
      by_cases h1 : x.val + 1 < m
      · rw [Nat.mod_eq_of_lt h1, Function.iterate_succ_apply']
      · have hxm : x.val + 1 = m := by omega
        rw [hxm, Nat.mod_self]
        simp only [Function.iterate_zero, id_eq]
        have hstep : σ ((σ^[x.val]) a) = (σ^[x.val + 1]) a := (Function.iterate_succ_apply' σ x.val a).symm
        rw [hstep, hxm, ha_m]
    · have hm : 0 < m := by omega
      have hlt : (x.val - m + 1) % m < m := Nat.mod_lt _ hm
      have hge : ¬ (m + (x.val - m + 1) % m < m) := by omega
      have hsub : m + (x.val - m + 1) % m - m = (x.val - m + 1) % m := by omega
      simp only [hx, ↓reduceDIte, hge, ↓reduceIte, hsub]
      by_cases h1 : x.val - m + 1 < m
      · rw [Nat.mod_eq_of_lt h1, Function.iterate_succ_apply']
      · have hxm : x.val - m + 1 = m := by omega
        rw [hxm, Nat.mod_self]
        simp only [Function.iterate_zero, id_eq]
        have hstep : σ ((σ^[x.val - m]) b) = (σ^[x.val - m + 1]) b :=
          (Function.iterate_succ_apply' σ (x.val - m) b).symm
        rw [hstep, hxm, hb_m]
  let G' : SimpleGraph (Fin (2 * m)) := G.comap e
  refine ⟨G', ?_, ?_, ?_⟩
  · intro u v
    change G.Adj (e (canonShiftEquiv m u)) (e (canonShiftEquiv m v)) ↔ G.Adj (e u) (e v)
    rw [he_comm u, he_comm v, haut]
  · intro s hs
    have hmap : G.IsNClique 3 (s.map e.toEmbedding) := by
      rw [SimpleGraph.isNClique_iff] at hs ⊢
      refine ⟨?_, by rw [Finset.card_map, hs.2]⟩
      intro x hx y hy hne
      simp only [Finset.coe_map, Set.mem_image, Finset.mem_coe] at hx hy
      rcases hx with ⟨u, hu, rfl⟩
      rcases hy with ⟨v, hv, rfl⟩
      have huv : u ≠ v := fun h => hne (congrArg e h)
      exact hs.1 hu hv huv
    exact hcf (s.map e.toEmbedding) hmap
  · intro s hs
    have hmap : G.IsNIndepSet k (s.map e.toEmbedding) := by
      rw [SimpleGraph.isNIndepSet_iff] at hs ⊢
      refine ⟨?_, by rw [Finset.card_map, hs.2]⟩
      intro x hx y hy hne
      simp only [Finset.coe_map, Set.mem_image, Finset.mem_coe] at hx hy
      rcases hx with ⟨u, hu, rfl⟩
      rcases hy with ⟨v, hv, rfl⟩
      have huv : u ≠ v := fun h => hne (congrArg e h)
      exact hs.1 hu hv huv
    exact hind (s.map e.toEmbedding) hmap

/-- Bridge between Mathlib's `SimpleGraph.indepNum < k` and `NoIndSet G k`. -/
theorem noIndSet_of_indepNum_lt {V : Type*} [Fintype V] {G : SimpleGraph V} {k : Nat}
    (h : G.indepNum < k) : NoIndSet G k := by
  intro s hs
  have hle : s.card ≤ G.indepNum := hs.1.card_le_indepNum
  rw [hs.2] at hle
  omega

theorem indepNum_lt_of_noIndSet {V : Type*} [Fintype V] {G : SimpleGraph V} {k : Nat}
    (h : NoIndSet G k) : G.indepNum < k := by
  by_contra hge
  have hk_le : k ≤ G.indepNum := by omega
  rcases G.exists_isNIndepSet_indepNum with ⟨s, hs⟩
  have hcard : k ≤ s.card := by rw [hs.2]; exact hk_le
  rcases Finset.exists_subset_card_eq hcard with ⟨t, hts, htc⟩
  have ht_ind : G.IsNIndepSet k t := by
    rw [SimpleGraph.isNIndepSet_iff]
    refine ⟨?_, htc⟩
    rw [SimpleGraph.isIndepSet_iff]
    intro x hx y hy hne
    exact hs.1 (hts hx) (hts hy) hne
  exact h t ht_ind

/-! ## Canonical pair-orbit variable map matching P29 `orbital_cnf.py` (generic in m) -/

/-- Closed-form 0-indexed pair-orbit variable ID matching `orbital_cnf.py` for all `m >= 1`. -/
def orbitVarNat (m u v : Nat) : Nat :=
  let a := min u v
  let b := max u v
  if a < m ∧ b < m then
    let d := b - a
    min d (m - d) - 1
  else if a < m then
    m / 2 + (b - a) % m
  else
    let d := b - a
    m / 2 + m + (min d (m - d) - 1)

/-- Canonical representative vertex pair `(u₀, v₀)` for 0-indexed variable ID `idx`. -/
def orbitRep (m idx : Nat) : Nat × Nat :=
  if idx < m / 2 then
    (0, idx + 1)
  else if idx < m / 2 + m then
    (0, m + (idx - m / 2))
  else
    (m, m + (idx - (m / 2 + m)) + 1)

/-- Induced SAT valuation `Nat → Prop` from a `canonShiftEquiv m`-invariant graph `G'`. -/
def valOfGraph (m : Nat) (G' : SimpleGraph (Fin (2 * m))) : Sat.Valuation := fun idx =>
  let p := orbitRep m idx
  if h : p.1 < 2 * m ∧ p.2 < 2 * m then
    G'.Adj ⟨p.1, h.1⟩ ⟨p.2, h.2⟩
  else
    False

theorem orbitVarNat_symm (m u v : Nat) : orbitVarNat m u v = orbitVarNat m v u := by
  unfold orbitVarNat
  simp [Nat.min_comm, Nat.max_comm]

private theorem valOfGraph_orbitVar_lt {m : Nat} (G' : SimpleGraph (Fin (2 * m)))
    (hinv : IsAut G' (canonShiftEquiv m)) (u v : Fin (2 * m)) (huv : u.val < v.val) :
    valOfGraph m G' (orbitVarNat m u.val v.val) ↔ G'.Adj u v := by
  have hm : 0 < m := by omega
  have hmin : min u.val v.val = u.val := Nat.min_eq_left (Nat.le_of_lt huv)
  have hmax : max u.val v.val = v.val := Nat.max_eq_right (Nat.le_of_lt huv)
  by_cases hu : u.val < m
  · by_cases hv : v.val < m
    · -- Block (0, 0)
      have horb : orbitVarNat m u.val v.val = min (v.val - u.val) (m - (v.val - u.val)) - 1 := by
        unfold orbitVarNat; simp [hmin, hmax, hu, hv]
      rw [horb]
      set d := v.val - u.val
      have hd_pos : 0 < d := by omega
      have hd_lt : d < m := by omega
      set d' := min d (m - d)
      have hd'_pos : 0 < d' := by omega
      have hd'_le : d' ≤ m / 2 := by omega
      have hrep : orbitRep m (d' - 1) = (0, d') := by
        unfold orbitRep
        have : d' - 1 < m / 2 := by omega
        simp [this]
        omega
      have hbd : 0 < 2 * m ∧ d' < 2 * m := by omega
      simp only [valOfGraph, hrep, hbd]
      have hd'_ltm : (⟨d', hbd.2⟩ : Fin (2 * m)).val < m := by dsimp; omega
      by_cases hle : d ≤ m - d
      · have hd'eq : d' = d := Nat.min_eq_left hle
        have hstep := hinv.iterate u.val ⟨0, hbd.1⟩ ⟨d', hbd.2⟩
        have h1 : ((canonShiftEquiv m)^[u.val]) ⟨0, hbd.1⟩ = u := by
          apply Fin.ext; rw [canonShift_iterate_lt u.val _ hm]; simp [Nat.mod_eq_of_lt hu]
        have h2 : ((canonShiftEquiv m)^[u.val]) ⟨d', hbd.2⟩ = v := by
          apply Fin.ext; rw [canonShift_iterate_lt u.val _ hd'_ltm]; simp [hd'eq]
          have : d + u.val = v.val := by omega
          rw [this, Nat.mod_eq_of_lt hv]
        rw [h1, h2] at hstep
        exact hstep.symm
      · have hd'eq : d' = m - d := Nat.min_eq_right (by omega)
        have hstep := hinv.iterate v.val ⟨0, hbd.1⟩ ⟨d', hbd.2⟩
        have h1 : ((canonShiftEquiv m)^[v.val]) ⟨0, hbd.1⟩ = v := by
          apply Fin.ext; rw [canonShift_iterate_lt v.val _ hm]; simp [Nat.mod_eq_of_lt hv]
        have h2 : ((canonShiftEquiv m)^[v.val]) ⟨d', hbd.2⟩ = u := by
          apply Fin.ext; rw [canonShift_iterate_lt v.val _ hd'_ltm]; simp [hd'eq]
          have : m - d + v.val = u.val + m := by omega
          rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt hu]
        rw [h1, h2] at hstep
        exact hstep.symm.trans (G'.adj_comm v u)
    · -- Block (0, 1)
      have horb : orbitVarNat m u.val v.val = m / 2 + (v.val - u.val) % m := by
        unfold orbitVarNat; simp [hmin, hmax, hu, hv]
      rw [horb]
      set d := (v.val - u.val) % m
      have hd_lt : d < m := Nat.mod_lt _ hm
      have hrep : orbitRep m (m / 2 + d) = (0, m + d) := by
        unfold orbitRep
        have h1 : ¬ (m / 2 + d < m / 2) := by omega
        have h2 : m / 2 + d < m / 2 + m := by omega
        simp [h1, h2]
      have hbd : 0 < 2 * m ∧ m + d < 2 * m := by omega
      simp only [valOfGraph, hrep, hbd]
      have hmd_ge : m ≤ (⟨m + d, hbd.2⟩ : Fin (2 * m)).val := by dsimp; omega
      have hstep := hinv.iterate u.val ⟨0, hbd.1⟩ ⟨m + d, hbd.2⟩
      have h1 : ((canonShiftEquiv m)^[u.val]) ⟨0, hbd.1⟩ = u := by
        apply Fin.ext; rw [canonShift_iterate_lt u.val _ hm]; simp [Nat.mod_eq_of_lt hu]
      have h2 : ((canonShiftEquiv m)^[u.val]) ⟨m + d, hbd.2⟩ = v := by
        apply Fin.ext
        rw [canonShift_iterate_ge u.val _ hmd_ge]
        have hsub : m + d - m = d := by omega
        rw [hsub]
        have hmod : (d + u.val) % m = v.val - m := by
          dsimp only [d]
          rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
          have hvu : v.val - u.val + u.val = (v.val - m) + m := by omega
          rw [hvu, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
        rw [hmod]; omega
      rw [h1, h2] at hstep
      exact hstep.symm
  · -- Block (1, 1)
    have hv : ¬ (v.val < m) := by omega
    have horb : orbitVarNat m u.val v.val = m / 2 + m + (min (v.val - u.val) (m - (v.val - u.val)) - 1) := by
      unfold orbitVarNat; simp [hmin, hmax, hu]
    rw [horb]
    set d := v.val - u.val
    have hd_pos : 0 < d := by omega
    have hd_lt : d < m := by omega
    set d' := min d (m - d)
    have hd'_pos : 0 < d' := by omega
    have hd'_le : d' ≤ m / 2 := by omega
    have hrep : orbitRep m (m / 2 + m + (d' - 1)) = (m, m + d') := by
      unfold orbitRep
      have h1 : ¬ (m / 2 + m + (d' - 1) < m / 2) := by omega
      have h2 : ¬ (m / 2 + m + (d' - 1) < m / 2 + m) := by omega
      simp [h1, h2]
      omega
    have hbd : m < 2 * m ∧ m + d' < 2 * m := by omega
    simp only [valOfGraph, hrep, hbd]
    have hmd'_ge : m ≤ (⟨m + d', hbd.2⟩ : Fin (2 * m)).val := by dsimp; omega
    by_cases hle : d ≤ m - d
    · have hd'eq : d' = d := Nat.min_eq_left hle
      have hstep := hinv.iterate (u.val - m) ⟨m, hbd.1⟩ ⟨m + d', hbd.2⟩
      have h1 : ((canonShiftEquiv m)^[u.val - m]) ⟨m, hbd.1⟩ = u := by
        apply Fin.ext; rw [canonShift_iterate_ge (u.val - m) _ (Nat.le_refl m)]
        simp [Nat.mod_eq_of_lt (by omega : u.val - m < m)]; omega
      have h2 : ((canonShiftEquiv m)^[u.val - m]) ⟨m + d', hbd.2⟩ = v := by
        apply Fin.ext; rw [canonShift_iterate_ge (u.val - m) _ hmd'_ge]
        have hsub : m + d' - m = d' := by omega
        rw [hsub, hd'eq]
        have : d + (u.val - m) = v.val - m := by omega
        rw [this, Nat.mod_eq_of_lt (by omega : v.val - m < m)]; omega
      rw [h1, h2] at hstep
      exact hstep.symm
    · have hd'eq : d' = m - d := Nat.min_eq_right (by omega)
      have hstep := hinv.iterate (v.val - m) ⟨m, hbd.1⟩ ⟨m + d', hbd.2⟩
      have h1 : ((canonShiftEquiv m)^[v.val - m]) ⟨m, hbd.1⟩ = v := by
        apply Fin.ext; rw [canonShift_iterate_ge (v.val - m) _ (Nat.le_refl m)]
        simp [Nat.mod_eq_of_lt (by omega : v.val - m < m)]; omega
      have h2 : ((canonShiftEquiv m)^[v.val - m]) ⟨m + d', hbd.2⟩ = u := by
        apply Fin.ext; rw [canonShift_iterate_ge (v.val - m) _ hmd'_ge]
        have hsub : m + d' - m = d' := by omega
        rw [hsub, hd'eq]
        have : m - d + (v.val - m) = (u.val - m) + m := by omega
        rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega : u.val - m < m)]; omega
      rw [h1, h2] at hstep
      exact hstep.symm.trans (G'.adj_comm v u)

/-- Orbit invariance: `valOfGraph` on `orbitVarNat m u v` equals `G'.Adj u v` for all `u ≠ v`. -/
theorem valOfGraph_orbitVar {m : Nat} (G' : SimpleGraph (Fin (2 * m)))
    (hinv : IsAut G' (canonShiftEquiv m)) (u v : Fin (2 * m)) (hne : u ≠ v) :
    valOfGraph m G' (orbitVarNat m u.val v.val) ↔ G'.Adj u v := by
  rcases Nat.lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
  · exact valOfGraph_orbitVar_lt G' hinv u v hlt
  · rw [orbitVarNat_symm, G'.adj_comm]
    exact valOfGraph_orbitVar_lt G' hinv v u hgt

/-! ## Generic Lemma (L2): Soundness of TRI and IND witness-checked clauses (generic in m, k) -/

private theorem not_satisfies_mem_neg {v : Sat.Valuation} {c : List Sat.Literal}
    (hns : ¬ Sat.Valuation.satisfies v c) {i : Nat} (hm : Sat.Literal.neg i ∈ c) : v i := by
  induction c with
  | nil => cases hm
  | cons l cs ih =>
    cases hm with
    | head =>
      by_contra hni
      exact hns (fun hi => False.elim (hni hi))
    | tail _ hm' =>
      exact ih (fun hcs => hns (fun _ => hcs)) hm'

private theorem not_satisfies_mem_pos {v : Sat.Valuation} {c : List Sat.Literal}
    (hns : ¬ Sat.Valuation.satisfies v c) {i : Nat} (hm : Sat.Literal.pos i ∈ c) : ¬ v i := by
  induction c with
  | nil => cases hm
  | cons l cs ih =>
    cases hm with
    | head =>
      intro hi
      exact hns (fun hni => False.elim (hni hi))
    | tail _ hm' =>
      exact ih (fun hcs => hns (fun _ => hcs)) hm'

def hasNegLit : List Sat.Literal → Nat → Bool
  | [], _ => false
  | Sat.Literal.neg j :: cs, i => (j == i) || hasNegLit cs i
  | _ :: cs, i => hasNegLit cs i

def hasPosLit : List Sat.Literal → Nat → Bool
  | [], _ => false
  | Sat.Literal.pos j :: cs, i => (j == i) || hasPosLit cs i
  | _ :: cs, i => hasPosLit cs i

private theorem mem_of_hasNegLit {c : List Sat.Literal} {i : Nat} (h : hasNegLit c i = true) :
    Sat.Literal.neg i ∈ c := by
  induction c with
  | nil => simp [hasNegLit] at h
  | cons l cs ih =>
    cases l with
    | pos j => exact List.Mem.tail _ (ih h)
    | neg j =>
      simp only [hasNegLit, Bool.or_eq_true, beq_iff_eq] at h
      rcases h with rfl | h'
      · exact List.Mem.head _
      · exact List.Mem.tail _ (ih h')

private theorem mem_of_hasPosLit {c : List Sat.Literal} {i : Nat} (h : hasPosLit c i = true) :
    Sat.Literal.pos i ∈ c := by
  induction c with
  | nil => simp [hasPosLit] at h
  | cons l cs ih =>
    cases l with
    | neg j => exact List.Mem.tail _ (ih h)
    | pos j =>
      simp only [hasPosLit, Bool.or_eq_true, beq_iff_eq] at h
      rcases h with rfl | h'
      · exact List.Mem.head _
      · exact List.Mem.tail _ (ih h')

/-- Pure Boolean checker for a TRI clause witness `(u, v, w)`. -/
def checkTriClause (m : Nat) (c : Sat.Clause) (u v w : Nat) : Bool :=
  (u < 2 * m) && (v < 2 * m) && (w < 2 * m) &&
  (u != v) && (u != w) && (v != w) &&
  hasNegLit c (orbitVarNat m u v) &&
  hasNegLit c (orbitVarNat m u w) &&
  hasNegLit c (orbitVarNat m v w)

/-- **Generic Lemma (L2-TRI)**: Any TRI-witnessed clause holds under `valOfGraph m G'` if `G'.CliqueFree 3`. -/
theorem L2_tri {m : Nat} (G' : SimpleGraph (Fin (2 * m)))
    (hinv : IsAut G' (canonShiftEquiv m)) (hcf : G'.CliqueFree 3)
    (c : Sat.Clause) (u v w : Nat) (hchk : checkTriClause m c u v w = true) :
    Sat.Valuation.satisfies (valOfGraph m G') c := by
  simp only [checkTriClause, Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne] at hchk
  rcases hchk with ⟨⟨⟨⟨⟨⟨⟨⟨hu, hv⟩, hw⟩, huv⟩, huw⟩, hvw⟩, h_uv⟩, h_uw⟩, h_vw⟩
  by_contra hns
  let fu : Fin (2 * m) := ⟨u, hu⟩
  let fv : Fin (2 * m) := ⟨v, hv⟩
  let fw : Fin (2 * m) := ⟨w, hw⟩
  have h1 : G'.Adj fu fv :=
    (valOfGraph_orbitVar G' hinv fu fv (fun h => huv (congrArg Fin.val h))).mp
      (not_satisfies_mem_neg hns (mem_of_hasNegLit h_uv))
  have h2 : G'.Adj fu fw :=
    (valOfGraph_orbitVar G' hinv fu fw (fun h => huw (congrArg Fin.val h))).mp
      (not_satisfies_mem_neg hns (mem_of_hasNegLit h_uw))
  have h3 : G'.Adj fv fw :=
    (valOfGraph_orbitVar G' hinv fv fw (fun h => hvw (congrArg Fin.val h))).mp
      (not_satisfies_mem_neg hns (mem_of_hasNegLit h_vw))
  have hcl : G'.IsNClique 3 {fu, fv, fw} :=
    SimpleGraph.is3Clique_triple_iff.mpr ⟨h1, h2, h3⟩
  exact hcf {fu, fv, fw} hcl

def allBound (n : Nat) : List Nat → Bool
  | [] => true
  | x :: xs => (x < n) && allBound n xs

def allDistinct : List Nat → Bool
  | [] => true
  | x :: xs => xs.all (fun y => x != y) && allDistinct xs

def allPairsPos (m : Nat) (c : Sat.Clause) : List Nat → Bool
  | [] => true
  | x :: xs => xs.all (fun y => hasPosLit c (orbitVarNat m x y)) && allPairsPos m c xs

/-- Pure Boolean checker for an IND clause witness `ws` of `k` vertices. -/
def checkIndClause (m k : Nat) (c : Sat.Clause) (ws : List Nat) : Bool :=
  (ws.length == k) && allBound (2 * m) ws && allDistinct ws && allPairsPos m c ws

private theorem mem_lt_of_allBound {n : Nat} {xs : List Nat} (h : allBound n xs = true)
    {x : Nat} (hx : x ∈ xs) : x < n := by
  induction xs with
  | nil => cases hx
  | cons a as ih =>
    simp only [allBound, Bool.and_eq_true, decide_eq_true_eq] at h
    cases hx with
    | head => exact h.1
    | tail _ hx' => exact ih h.2 hx'

private theorem nodup_of_allDistinct {xs : List Nat} (h : allDistinct xs = true) : xs.Nodup := by
  induction xs with
  | nil => exact List.nodup_nil
  | cons a as ih =>
    simp only [allDistinct, Bool.and_eq_true, List.all_eq_true, bne_iff_ne] at h
    exact List.nodup_cons.mpr ⟨fun ha => h.1 a ha rfl, ih h.2⟩

private theorem hasPosLit_of_allPairsPos {m : Nat} {c : Sat.Clause} {xs : List Nat}
    (h : allPairsPos m c xs = true) {x y : Nat} (hx : x ∈ xs) (hy : y ∈ xs) (hne : x ≠ y) :
    hasPosLit c (orbitVarNat m x y) = true := by
  induction xs with
  | nil => cases hx
  | cons a as ih =>
    simp only [allPairsPos, Bool.and_eq_true, List.all_eq_true] at h
    cases hx with
    | head =>
      cases hy with
      | head => exact False.elim (hne rfl)
      | tail _ hy' => exact h.1 y hy'
    | tail _ hx' =>
      cases hy with
      | head =>
        rw [orbitVarNat_symm]
        exact h.1 x hx'
      | tail _ hy' =>
        exact ih h.2 hx' hy'

/-- **Generic Lemma (L2-IND)**: Any IND-witnessed clause holds under `valOfGraph m G'` if `NoIndSet G' k`. -/
theorem L2_ind {m k : Nat} (G' : SimpleGraph (Fin (2 * m)))
    (hinv : IsAut G' (canonShiftEquiv m)) (hind : NoIndSet G' k)
    (c : Sat.Clause) (ws : List Nat) (hchk : checkIndClause m k c ws = true) :
    Sat.Valuation.satisfies (valOfGraph m G') c := by
  simp only [checkIndClause, Bool.and_eq_true, beq_iff_eq] at hchk
  rcases hchk with ⟨⟨⟨hlen, hbd⟩, hdist⟩, hpairs⟩
  by_contra hns
  have hnd : ws.Nodup := nodup_of_allDistinct hdist
  let finList : List (Fin (2 * m)) :=
    ws.attach.map (fun ⟨x, hx⟩ => ⟨x, mem_lt_of_allBound hbd hx⟩)
  have hfin_nd : finList.Nodup := by
    apply List.Nodup.map
    · intro ⟨x, hx⟩ ⟨y, hy⟩ hxy
      have : x = y := congrArg Fin.val hxy
      exact Subtype.ext this
    · exact List.Nodup.attach hnd
  let s : Finset (Fin (2 * m)) := finList.toFinset
  have hcard : s.card = k := by
    rw [List.toFinset_card_of_nodup hfin_nd]
    simp [finList, hlen]
  have hind_s : G'.IsIndepSet (s : Set (Fin (2 * m))) := by
    rw [SimpleGraph.isIndepSet_iff]
    intro u hu v hv hne
    simp only [Finset.mem_coe, s, List.mem_toFinset, finList, List.mem_map, List.mem_attach,
      true_and, Subtype.exists] at hu hv
    rcases hu with ⟨x, hx, rfl⟩
    rcases hv with ⟨y, hy, rfl⟩
    have hxy : x ≠ y := fun h => hne (Fin.ext h)
    have hpos := hasPosLit_of_allPairsPos hpairs hx hy hxy
    have hnv : ¬ valOfGraph m G' (orbitVarNat m x y) :=
      not_satisfies_mem_pos hns (mem_of_hasPosLit hpos)
    intro hadj
    exact hnv ((valOfGraph_orbitVar G' hinv ⟨x, _⟩ ⟨y, _⟩ hne).mpr hadj)
  exact hind s ⟨hind_s, hcard⟩

/-- Per-clause semantic witness (`TRI` 3-set or `IND` `k`-set). -/
inductive ClauseWitness
  | tri (u v w : Nat)
  | ind (ws : List Nat)

def checkClause (m k : Nat) (c : Sat.Clause) : ClauseWitness → Bool
  | .tri u v w => checkTriClause m c u v w
  | .ind ws => checkIndClause m k c ws

def checkFmla (m k : Nat) : List Sat.Clause → List ClauseWitness → Bool
  | [], [] => true
  | c :: cs, w :: ws => checkClause m k c w && checkFmla m k cs ws
  | _, _ => false

/-- **Generic Formula Soundness (L2)**: If every clause of `f : Sat.Fmla` passes `checkFmla`,
    then `valOfGraph m G'` satisfies `f`. -/
theorem L2_fmla {m k : Nat} (G' : SimpleGraph (Fin (2 * m)))
    (hinv : IsAut G' (canonShiftEquiv m)) (hcf : G'.CliqueFree 3) (hind : NoIndSet G' k)
    (f : List Sat.Clause) (ws : List ClauseWitness) (hchk : checkFmla m k f ws = true) :
    Sat.Valuation.satisfies_fmla (valOfGraph m G') f := by
  refine ⟨fun c hc => ?_⟩
  induction f generalizing ws with
  | nil => cases hc
  | cons c0 cs ih =>
    cases ws with
    | nil => simp [checkFmla] at hchk
    | cons w0 ws' =>
      simp only [checkFmla, Bool.and_eq_true] at hchk
      cases hc with
      | head =>
        cases w0 with
        | tri u v w => exact L2_tri G' hinv hcf c u v w hchk.1
        | ind l => exact L2_ind G' hinv hind c l hchk.1
      | tail _ hc' =>
        exact ih ws' hchk.2 hc'

/-- **Generic End-to-End Master Theorem (for arbitrary `m, k`)**:
    Combines `(L1)`, `(L2)`, and a kernel-replayed LRAT refutation `Sat.Fmla.proof f Sat.Clause.nil`
    into a graph-level nonexistence theorem with existential bicirculant automorphism `σ`. -/
theorem bicirculant_ramsey_unsat {m k : Nat}
    (f : Sat.Fmla) (href : Sat.Fmla.proof f Sat.Clause.nil)
    (ws : List ClauseWitness) (hchk : checkFmla m k f ws = true)
    (G : SimpleGraph (Fin (2 * m))) (σ : Equiv.Perm (Fin (2 * m)))
    (haut : IsAut G σ) (hcyc : HasTwoCycles m σ) :
    ¬ (G.CliqueFree 3 ∧ G.indepNum < k) := by
  intro ⟨hcf, hind_lt⟩
  have hind : NoIndSet G k := noIndSet_of_indepNum_lt hind_lt
  rcases L1_conjugation_wlog G hcf hind σ haut hcyc with ⟨G', hinv', hcf', hind'⟩
  have hsat : Sat.Valuation.satisfies_fmla (valOfGraph m G') f :=
    L2_fmla G' hinv' hcf' hind' f ws hchk
  exact href (valOfGraph m G') hsat


theorem L2_fmla_append {v : Sat.Valuation} {f₁ f₂ : List Sat.Clause}
    (h₁ : Sat.Valuation.satisfies_fmla v f₁) (h₂ : Sat.Valuation.satisfies_fmla v f₂) :
    Sat.Valuation.satisfies_fmla v (f₁ ++ f₂) := by
  refine ⟨fun c hc => ?_⟩
  rcases List.mem_append.mp hc with h | h
  · exact h₁.prop c h
  · exact h₂.prop c h

theorem L2_fmla_append_and {v : Sat.Valuation} {f₁ f₂ : Sat.Fmla}
    (h₁ : Sat.Valuation.satisfies_fmla v f₁) (h₂ : Sat.Valuation.satisfies_fmla v f₂) :
    Sat.Valuation.satisfies_fmla v (Sat.Fmla.and f₁ f₂) :=
  L2_fmla_append h₁ h₂

/-- Master theorem taking a direct proof of `satisfies_fmla` (for modular large-CNF proofs). -/
theorem bicirculant_ramsey_unsat_direct {m k : Nat}
    (f : Sat.Fmla) (href : Sat.Fmla.proof f Sat.Clause.nil)
    (hsat : ∀ G' : SimpleGraph (Fin (2 * m)),
      IsAut G' (canonShiftEquiv m) → G'.CliqueFree 3 → NoIndSet G' k →
      Sat.Valuation.satisfies_fmla (valOfGraph m G') f)
    (G : SimpleGraph (Fin (2 * m))) (σ : Equiv.Perm (Fin (2 * m)))
    (haut : IsAut G σ) (hcyc : HasTwoCycles m σ) :
    ¬ (G.CliqueFree 3 ∧ G.indepNum < k) := by
  intro ⟨hcf, hind_lt⟩
  have hind : NoIndSet G k := noIndSet_of_indepNum_lt hind_lt
  rcases L1_conjugation_wlog G hcf hind σ haut hcyc with ⟨G', hinv', hcf', hind'⟩
  exact href (valOfGraph m G') (hsat G' hinv' hcf' hind')

end BicirculantBridge
