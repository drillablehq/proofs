import Probe.BridgeCore

open BicirculantBridge

namespace Witness22

/-- Exact 21-bit P29 bicirculant symbol for the unique bicirculant `(3, 7; 22)` graph
    (verified against McKay's complete `r37_22.g6` catalogue of 191 graphs in P37). -/
def bits22 : List Bool :=
  [true, false, false, true, false, true, false, false, false, false,
   false, false, false, false, true, false, false, false, false, true, true]

def adj22Bool (u v : Nat) : Bool :=
  (u != v) && bits22.getD (orbitVarNat 11 u v) false

/-- The unique bicirculant `(3, 7; 22)` graph on `Fin 22` (`6`-regular, triangle-free, `α = 6`). -/
def graph22 : SimpleGraph (Fin 22) where
  Adj u v := adj22Bool u.val v.val = true
  symm := ⟨fun u v h => by
    unfold adj22Bool at h ⊢
    rw [orbitVarNat_symm]
    simp only [Bool.and_eq_true, bne_iff_ne] at h ⊢
    exact ⟨h.1.symm, h.2⟩⟩
  loopless := ⟨fun u h => by
    simp [adj22Bool] at h⟩

private theorem orbitVar11_shift (u v : Fin 22) :
    orbitVarNat 11 (canonShiftEquiv 11 u).val (canonShiftEquiv 11 v).val = orbitVarNat 11 u.val v.val := by
  have hchk : (List.range 22).all (fun a => (List.range 22).all (fun b =>
      let sa := if a < 11 then (a + 1) % 11 else 11 + (a - 11 + 1) % 11
      let sb := if b < 11 then (b + 1) % 11 else 11 + (b - 11 + 1) % 11
      orbitVarNat 11 sa sb == orbitVarNat 11 a b)) = true := rfl
  simp only [List.all_eq_true, List.mem_range, beq_iff_eq] at hchk
  have h := hchk u.val u.isLt v.val v.isLt
  by_cases hu : u.val < 11 <;> by_cases hv : v.val < 11 <;>
    simpa [canonShiftEquiv, canonShiftFn, hu, hv] using h

theorem graph22_bicirculant :
    IsAut graph22 (canonShiftEquiv 11) ∧ HasTwoCycles 11 (canonShiftEquiv 11) := by
  refine ⟨?_, canonShift_hasTwoCycles (by omega)⟩
  intro u v
  change adj22Bool (canonShiftEquiv 11 u).val (canonShiftEquiv 11 v).val = true ↔
         adj22Bool u.val v.val = true
  unfold adj22Bool
  rw [orbitVar11_shift u v]
  have hne : ((canonShiftEquiv 11 u).val != (canonShiftEquiv 11 v).val) = (u.val != v.val) := by
    by_cases h : u = v
    · subst h; simp
    · have h1 : canonShiftEquiv 11 u ≠ canonShiftEquiv 11 v :=
        fun e => h ((canonShiftEquiv 11).injective e)
      have hv1 : (canonShiftEquiv 11 u).val ≠ (canonShiftEquiv 11 v).val := Fin.val_ne_of_ne h1
      have hv2 : u.val ≠ v.val := Fin.val_ne_of_ne h
      rw [bne_iff_ne.mpr hv1, bne_iff_ne.mpr hv2]
  rw [hne]

/-- Proved computable triangle-free checker over `0 ≤ a < b < c < n`. -/
def checkNoTriFast (n : Nat) (adj : Nat → Nat → Bool) : Bool :=
  (List.range n).all fun a =>
    (List.range n).all fun b =>
      if !(a < b && adj a b) then true
      else (List.range n).all fun c =>
        if !(b < c) then true
        else !(adj a c && adj b c)

private theorem noTri_ordered {n : Nat} {adj : Nat → Nat → Bool}
    (hchk : checkNoTriFast n adj = true)
    (a b c : Nat) (ha : a < n) (hb : b < n) (hc : c < n)
    (hab : a < b) (hbc : b < c)
    (h1 : adj a b = true) (h2 : adj a c = true) (h3 : adj b c = true) : False := by
  simp only [checkNoTriFast, List.all_eq_true, List.mem_range] at hchk
  have h := hchk a ha b hb
  have hcond : (a < b && adj a b) = true := by simp [hab, h1]
  simp only [hcond, Bool.not_true, Bool.false_eq_true, ↓reduceIte, List.all_eq_true, List.mem_range] at h
  have hc' := h c hc
  simp [hbc, h2, h3] at hc'

theorem graph22_cliqueFree3 : graph22.CliqueFree 3 := by
  have hchk : checkNoTriFast 22 adj22Bool = true := rfl
  have hsym : ∀ x y, adj22Bool x y = adj22Bool y x := by
    intro x y; unfold adj22Bool; rw [orbitVarNat_symm]
    by_cases h : x = y
    · subst h; simp
    · rw [bne_iff_ne.mpr h, bne_iff_ne.mpr (Ne.symm h)]
  intro s hs
  rw [SimpleGraph.isNClique_iff] at hs
  rcases Finset.card_eq_three.mp hs.2 with ⟨a, b, c, hab, hac, hbc, rfl⟩
  have h1 : adj22Bool a.val b.val = true := hs.1 (by simp) (by simp) hab
  have h2 : adj22Bool a.val c.val = true := hs.1 (by simp) (by simp) hac
  have h3 : adj22Bool b.val c.val = true := hs.1 (by simp) (by simp) hbc
  have hab' : a.val ≠ b.val := Fin.val_ne_of_ne hab
  have hac' : a.val ≠ c.val := Fin.val_ne_of_ne hac
  have hbc' : b.val ≠ c.val := Fin.val_ne_of_ne hbc
  rcases Nat.lt_or_gt_of_ne hab' with h_ab | h_ba
  · rcases Nat.lt_or_gt_of_ne hbc' with h_bc | h_cb
    · exact noTri_ordered hchk a.val b.val c.val a.isLt b.isLt c.isLt h_ab h_bc h1 h2 h3
    · rcases Nat.lt_or_gt_of_ne hac' with h_ac | h_ca
      · exact noTri_ordered hchk a.val c.val b.val a.isLt c.isLt b.isLt h_ac h_cb h2 h1 (by rw [hsym]; exact h3)
      · exact noTri_ordered hchk c.val a.val b.val c.isLt a.isLt b.isLt h_ca h_ab (by rw [hsym]; exact h2) (by rw [hsym]; exact h3) h1
  · rcases Nat.lt_or_gt_of_ne hac' with h_ac | h_ca
    · exact noTri_ordered hchk b.val a.val c.val b.isLt a.isLt c.isLt h_ba h_ac (by rw [hsym]; exact h1) h3 h2
    · rcases Nat.lt_or_gt_of_ne hbc' with h_bc | h_cb
      · exact noTri_ordered hchk b.val c.val a.val b.isLt c.isLt a.isLt h_bc h_ca h3 (by rw [hsym]; exact h1) (by rw [hsym]; exact h2)
      · exact noTri_ordered hchk c.val b.val a.val c.isLt b.isLt a.isLt h_cb h_ba (by rw [hsym]; exact h3) (by rw [hsym]; exact h2) (by rw [hsym]; exact h1)

/-- Generic sound backtracking independent-set searcher (for arbitrary `n, k, adj`). -/
def hasIndSetAux (n : Nat) (adj : Nat → Nat → Bool) : Nat → Nat → Nat → List Nat → Bool
  | 0, _, _, _ => true
  | _ + 1, 0, _, _ => false
  | k + 1, fuel + 1, start, chosen =>
    if n - start < k + 1 then false
    else
      (chosen.all (fun u => !adj start u) && hasIndSetAux n adj k fuel (start + 1) (start :: chosen))
      || hasIndSetAux n adj (k + 1) fuel (start + 1) chosen

/-- Completeness of `hasIndSetAux`: if an increasing `k`-element independent list `L` exists
    in `[start, n)` compatible with `chosen`, then `hasIndSetAux` returns `true`. -/
theorem hasIndSetAux_complete (n : Nat) (adj : Nat → Nat → Bool) :
    ∀ (fuel k start : Nat) (chosen L : List Nat),
      n - start ≤ fuel →
      L.length = k →
      L.Pairwise (· < ·) →
      (∀ x ∈ L, start ≤ x ∧ x < n) →
      (∀ x ∈ L, ∀ y ∈ L, x ≠ y → adj x y = false) →
      (∀ x ∈ L, ∀ u ∈ chosen, adj x u = false) →
      hasIndSetAux n adj k fuel start chosen = true := by
  intro fuel
  induction fuel with
  | zero =>
    intro k start chosen L hfuel hlen hpw hbd hind hch
    cases k with
    | zero => rfl
    | succ k' =>
      cases L with
      | nil => cases hlen
      | cons x xs =>
        have hx := hbd x (List.Mem.head _)
        omega
  | succ fuel ih =>
    intro k start chosen L hfuel hlen hpw hbd hind hch
    cases k with
    | zero => rfl
    | succ k' =>
      cases L with
      | nil => cases hlen
      | cons x xs =>
        have hx := hbd x (List.Mem.head _)
        -- Since L has k'+1 strictly increasing elements in [start, n), n - start >= k'+1!
        have hlen_bound : ∀ (l : List Nat) (lo : Nat),
            lo ≤ n → l.Pairwise (· < ·) → (∀ z ∈ l, lo ≤ z ∧ z < n) → lo + l.length ≤ n := by
          intro l
          induction l with
          | nil => intro lo hlo _ _; simp; omega
          | cons a as ihl =>
            intro lo _ hpw_l hbd_l
            have ha := hbd_l a (List.Mem.head _)
            rw [List.pairwise_cons] at hpw_l
            have hsub := ihl (a + 1) (by omega) hpw_l.2 (fun z hz => ⟨by have := hpw_l.1 z hz; omega, (hbd_l z (List.Mem.tail _ hz)).2⟩)
            simp only [List.length_cons] at *
            omega
        have hfit : ¬ (n - start < k' + 1) := by
          have := hlen_bound (x :: xs) start (by omega) hpw hbd
          rw [hlen] at this
          omega
        unfold hasIndSetAux
        simp only [hfit, ↓reduceIte, Bool.or_eq_true]
        by_cases hxs : x = start
        · left
          subst hxs
          rw [Bool.and_eq_true]
          refine ⟨?_, ?_⟩
          · rw [List.all_eq_true]
            intro u hu
            have := hch x (List.Mem.head _) u hu
            simp [this]
          · rw [List.pairwise_cons] at hpw
            apply ih k' (x + 1) (x :: chosen) xs (by omega) (by simpa using hlen) hpw.2
            · intro z hz
              exact ⟨by have := hpw.1 z hz; omega, (hbd z (List.Mem.tail _ hz)).2⟩
            · intro a ha b hb hab
              exact hind a (List.Mem.tail _ ha) b (List.Mem.tail _ hb) hab
            · intro z hz u hu
              cases hu with
              | head =>
                have hlt := hpw.1 z hz
                exact hind z (List.Mem.tail _ hz) x (List.Mem.head _) (by omega)
              | tail _ hu' =>
                exact hch z (List.Mem.tail _ hz) u hu'
        · right
          have hgt : start + 1 ≤ x := by omega
          apply ih (k' + 1) (start + 1) chosen (x :: xs) (by omega) hlen hpw
          · intro z hz
            cases hz with
            | head => exact ⟨hgt, hx.2⟩
            | tail _ hz' =>
              rw [List.pairwise_cons] at hpw
              have := hpw.1 z hz'
              exact ⟨by omega, (hbd z (List.Mem.tail _ hz')).2⟩
          · exact hind
          · exact hch

/-- Generic `NoIndSet` bridge from `hasIndSetAux n adj k n 0 [] = false`. -/
theorem noIndSet_of_hasIndSetAux {n k : Nat} {adj : Nat → Nat → Bool}
    {G : SimpleGraph (Fin n)} (hG : ∀ u v, G.Adj u v ↔ adj u.val v.val = true)
    (hchk : hasIndSetAux n adj k n 0 [] = false) : NoIndSet G k := by
  intro s hs
  rw [SimpleGraph.isNIndepSet_iff] at hs
  let img : Finset Nat := s.image Fin.val
  let L : List Nat := (List.range n).filter (fun x => decide (x ∈ img))
  have himg_card : img.card = k := by
    rw [Finset.card_image_of_injective s Fin.val_injective, hs.2]
  have hnd : L.Nodup := List.Nodup.filter _ List.nodup_range
  have htoFinset : L.toFinset = img := by
    ext x
    simp only [L, List.mem_toFinset, List.mem_filter, List.mem_range, decide_eq_true_eq]
    constructor
    · exact fun h => h.2
    · intro hx
      rcases Finset.mem_image.mp hx with ⟨u, _, rfl⟩
      exact ⟨u.isLt, hx⟩
  have hlen : L.length = k := by
    rw [← List.toFinset_card_of_nodup hnd, htoFinset, himg_card]
  have hpw : L.Pairwise (· < ·) := List.Pairwise.filter _ List.pairwise_lt_range
  have hmem : ∀ x ∈ L, ∃ u ∈ s, u.val = x := by
    intro x hx
    have h1 : x ∈ img := by
      have : x ∈ L.toFinset := List.mem_toFinset.mpr hx
      rwa [htoFinset] at this
    exact Finset.mem_image.mp h1
  have hbd : ∀ x ∈ L, 0 ≤ x ∧ x < n := by
    intro x hx
    rcases hmem x hx with ⟨u, _, rfl⟩
    exact ⟨Nat.zero_le _, u.isLt⟩
  have hind : ∀ x ∈ L, ∀ y ∈ L, x ≠ y → adj x y = false := by
    intro x hx y hy hxy
    rcases hmem x hx with ⟨u, hu, rfl⟩
    rcases hmem y hy with ⟨v, hv, rfl⟩
    have huv : u ≠ v := fun h => hxy (congrArg Fin.val h)
    have hna : ¬ G.Adj u v := hs.1 hu hv huv
    cases h : adj u.val v.val
    · rfl
    · exact False.elim (hna ((hG u v).mpr h))
  have htrue : hasIndSetAux n adj k n 0 [] = true :=
    hasIndSetAux_complete n adj n k 0 [] L (by omega) hlen hpw hbd hind (fun _ _ _ hu => by cases hu)
  rw [hchk] at htrue
  cases htrue

set_option maxHeartbeats 4000000 in
theorem graph22_noIndSet7 : NoIndSet graph22 7 :=
  noIndSet_of_hasIndSetAux (fun _ _ => Iff.rfl) rfl

/-- Explicit 6-vertex independent set `{0, 2, 5, 8, 12, 15}` in `graph22`. -/
theorem graph22_hasIndSet6 : ∃ s : Finset (Fin 22), graph22.IsNIndepSet 6 s := by
  let vs : List (Fin 22) := [⟨0, by omega⟩, ⟨2, by omega⟩, ⟨5, by omega⟩, ⟨8, by omega⟩, ⟨12, by omega⟩, ⟨15, by omega⟩]
  have hnd : vs.Nodup := by decide
  refine ⟨vs.toFinset, ?_, ?_⟩
  · rw [SimpleGraph.isIndepSet_iff]
    intro x hx y hy hne
    simp only [Finset.mem_coe, List.mem_toFinset, vs, List.mem_cons, List.not_mem_nil, or_false] at hx hy
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;>
    rcases hy with rfl | rfl | rfl | rfl | rfl | rfl <;>
    first
    | exact False.elim (hne rfl)
    | (change adj22Bool _ _ = true → False; intro h; cases h)
  · rw [List.toFinset_card_of_nodup hnd]; rfl

/-- **McKay `(3, 7; 22)` Non-Vacuity Theorem**:
    Exhibits a 22-vertex bicirculant graph (`a_2(7) = 22 > 21` cyclic max),
    triangle-free with independence number `α = 6` (`< 7`), proved with zero `sorry`,
    zero `Lean.ofReduceBool`, and only `[propext, Classical.choice, Quot.sound]`. -/
theorem mckay_3_7_22_nonvacuity :
    ∃ G : SimpleGraph (Fin 22),
      (∃ σ : Equiv.Perm (Fin 22), IsAut G σ ∧ HasTwoCycles 11 σ) ∧
      G.CliqueFree 3 ∧ G.indepNum = 6 := by
  refine ⟨graph22, ⟨canonShiftEquiv 11, graph22_bicirculant⟩, graph22_cliqueFree3, ?_⟩
  have hlt : graph22.indepNum < 7 := indepNum_lt_of_noIndSet graph22_noIndSet7
  rcases graph22_hasIndSet6 with ⟨s, hs⟩
  have hge : 6 ≤ graph22.indepNum := by
    have := hs.1.card_le_indepNum
    rw [hs.2] at this
    exact this
  omega

end Witness22

#print axioms Witness22.mckay_3_7_22_nonvacuity
