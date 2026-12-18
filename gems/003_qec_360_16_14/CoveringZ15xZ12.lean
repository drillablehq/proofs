import Init

namespace QEC360

/-- Grid dimensions for the [[360, 16, <=14]] bivariate bicycle code (arXiv:2606.02418v1, SHA 5fe79673ab). -/
def L : Nat := 15
def M : Nat := 12
def H : Nat := 180
def N : Nat := 360

/-- Block-internal cyclic shift by (dx, dy) in Z_15 x Z_12. -/
def shift180 (dx : Fin 15) (dy : Fin 12) (idx : Fin 180) : Fin 180 :=
  let u := idx.val / 12
  let v := idx.val % 12
  let u' := (u + dx.val) % 15
  let v' := (v + dy.val) % 12
  ⟨u' * 12 + v', by
    have hu : u' < 15 := Nat.mod_lt _ (by decide)
    have hv : v' < 12 := Nat.mod_lt _ (by decide)
    omega⟩

/-- Two-block (L and R) cyclic shift by (dx, dy) in Z_15 x Z_12 on Fin 360. -/
def shift360 (dx : Fin 15) (dy : Fin 12) (c : Fin 360) : Fin 360 :=
  if h : c.val < 180 then
    let s := shift180 dx dy ⟨c.val, h⟩
    ⟨s.val, by have := s.isLt; omega⟩
  else
    let s := shift180 dx dy ⟨c.val - 180, by have := c.isLt; omega⟩
    ⟨180 + s.val, by have := s.isLt; omega⟩

/-- Polynomial A = y^2 + y^4 + x^3 over F_2[Z_15 x Z_12]. -/
def entryA (r c : Fin 180) : Bool :=
  let ur := r.val / 12
  let vr := r.val % 12
  let uc := c.val / 12
  let vc := c.val % 12
  let t1 := (uc == ur) && (vc == (vr + 2) % 12)
  let t2 := (uc == ur) && (vc == (vr + 4) % 12)
  let t3 := (uc == (ur + 3) % 15) && (vc == vr)
  xor (xor t1 t2) t3

/-- Polynomial B = y^6 + x^2 + x^4 over F_2[Z_15 x Z_12]. -/
def entryB (r c : Fin 180) : Bool :=
  let ur := r.val / 12
  let vr := r.val % 12
  let uc := c.val / 12
  let vc := c.val % 12
  let t1 := (uc == ur) && (vc == (vr + 6) % 12)
  let t2 := (uc == (ur + 2) % 15) && (vc == vr)
  let t3 := (uc == (ur + 4) % 15) && (vc == vr)
  xor (xor t1 t2) t3

/-- Parity-check matrix H_X = [A | B] (180 x 360). -/
def entryHX (r : Fin 180) (c : Fin 360) : Bool :=
  if h : c.val < 180 then
    entryA r ⟨c.val, h⟩
  else
    entryB r ⟨c.val - 180, by have := c.isLt; omega⟩

/-- Parity-check matrix H_Z = [B^T | A^T] (180 x 360). -/
def entryHZ (r : Fin 180) (c : Fin 360) : Bool :=
  if h : c.val < 180 then
    entryB ⟨c.val, h⟩ r
  else
    entryA ⟨c.val - 180, by have := c.isLt; omega⟩ r

/-- Generator x = (1, 0) and inverse (14, 0); generator y = (0, 1) and inverse (0, 11). -/
def gx : Fin 15 × Fin 12 := (⟨1, by decide⟩, ⟨0, by decide⟩)
def gxInv : Fin 15 × Fin 12 := (⟨14, by decide⟩, ⟨0, by decide⟩)
def gy : Fin 15 × Fin 12 := (⟨0, by decide⟩, ⟨1, by decide⟩)
def gyInv : Fin 15 × Fin 12 := (⟨0, by decide⟩, ⟨11, by decide⟩)

private theorem shift180_div (dx : Fin 15) (dy : Fin 12) (idx : Fin 180) :
    (shift180 dx dy idx).val / 12 = (idx.val / 12 + dx.val) % 15 := by
  simp only [shift180]
  have hv : (idx.val % 12 + dy.val) % 12 < 12 := Nat.mod_lt _ (by decide)
  omega

private theorem shift180_mod (dx : Fin 15) (dy : Fin 12) (idx : Fin 180) :
    (shift180 dx dy idx).val % 12 = (idx.val % 12 + dy.val) % 12 := by
  simp only [shift180]
  have hv : (idx.val % 12 + dy.val) % 12 < 12 := Nat.mod_lt _ (by decide)
  omega

private theorem eq_mod15_shift (a b k : Nat) (ha : a < 15) (_hb : b < 15) :
    ((a + 1) % 15 == (b + k) % 15) = (a == ((b + 14) % 15 + k) % 15) := by
  cases h1 : ((a + 1) % 15 == (b + k) % 15) <;> cases h2 : (a == ((b + 14) % 15 + k) % 15)
  · rfl
  · exfalso
    have heq1 : (a + 1) % 15 ≠ (b + k) % 15 := by simpa using h1
    have heq2 : a = ((b + 14) % 15 + k) % 15 := eq_of_beq h2
    omega
  · exfalso
    have heq1 : (a + 1) % 15 = (b + k) % 15 := eq_of_beq h1
    have heq2 : a ≠ ((b + 14) % 15 + k) % 15 := by simpa using h2
    omega
  · rfl

private theorem eq_mod12_shift (a b k : Nat) (ha : a < 12) (_hb : b < 12) :
    ((a + 1) % 12 == (b + k) % 12) = (a == ((b + 11) % 12 + k) % 12) := by
  cases h1 : ((a + 1) % 12 == (b + k) % 12) <;> cases h2 : (a == ((b + 11) % 12 + k) % 12)
  · rfl
  · exfalso
    have heq1 : (a + 1) % 12 ≠ (b + k) % 12 := by simpa using h1
    have heq2 : a = ((b + 11) % 12 + k) % 12 := eq_of_beq h2
    omega
  · exfalso
    have heq1 : (a + 1) % 12 = (b + k) % 12 := eq_of_beq h1
    have heq2 : a ≠ ((b + 11) % 12 + k) % 12 := by simpa using h2
    omega
  · rfl

private theorem eq_mod15_shift_rev (a b k : Nat) (ha : a < 15) (_hb : b < 15) :
    (a == ((b + 1) % 15 + k) % 15) = ((a + 14) % 15 == (b + k) % 15) := by
  cases h1 : (a == ((b + 1) % 15 + k) % 15) <;> cases h2 : ((a + 14) % 15 == (b + k) % 15)
  · rfl
  · exfalso
    have heq1 : a ≠ ((b + 1) % 15 + k) % 15 := by simpa using h1
    have heq2 : (a + 14) % 15 = (b + k) % 15 := eq_of_beq h2
    omega
  · exfalso
    have heq1 : a = ((b + 1) % 15 + k) % 15 := eq_of_beq h1
    have heq2 : (a + 14) % 15 ≠ (b + k) % 15 := by simpa using h2
    omega
  · rfl

private theorem eq_mod12_shift_rev (a b k : Nat) (ha : a < 12) (_hb : b < 12) :
    (a == ((b + 1) % 12 + k) % 12) = ((a + 11) % 12 == (b + k) % 12) := by
  cases h1 : (a == ((b + 1) % 12 + k) % 12) <;> cases h2 : ((a + 11) % 12 == (b + k) % 12)
  · rfl
  · exfalso
    have heq1 : a ≠ ((b + 1) % 12 + k) % 12 := by simpa using h1
    have heq2 : (a + 11) % 12 = (b + k) % 12 := eq_of_beq h2
    omega
  · exfalso
    have heq1 : a = ((b + 1) % 12 + k) % 12 := eq_of_beq h1
    have heq2 : (a + 11) % 12 ≠ (b + k) % 12 := by simpa using h2
    omega
  · rfl

theorem entryA_gen_x (r c : Fin 180) :
    entryA r (shift180 gx.1 gx.2 c) = entryA (shift180 gxInv.1 gxInv.2 r) c := by
  simp only [entryA, shift180_div, shift180_mod, gx, gxInv, Nat.add_zero]
  have hur : r.val / 12 < 15 := by have := r.isLt; omega
  have huc : c.val / 12 < 15 := by have := c.isLt; omega
  have hvr : r.val % 12 < 12 := Nat.mod_lt _ (by decide)
  have hvc : c.val % 12 < 12 := Nat.mod_lt _ (by decide)
  rw [Nat.mod_eq_of_lt hvr, Nat.mod_eq_of_lt hvc]
  have h0 : ((c.val / 12 + 1) % 15 == r.val / 12) = (c.val / 12 == (r.val / 12 + 14) % 15) := by
    have := eq_mod15_shift (c.val / 12) (r.val / 12) 0 huc hur
    simpa [Nat.mod_eq_of_lt hur, Nat.mod_eq_of_lt (Nat.mod_lt (r.val / 12 + 14) (by decide : 0 < 15))] using this
  have h3 := eq_mod15_shift (c.val / 12) (r.val / 12) 3 huc hur
  rw [h0, h3]

theorem entryB_gen_x (r c : Fin 180) :
    entryB r (shift180 gx.1 gx.2 c) = entryB (shift180 gxInv.1 gxInv.2 r) c := by
  simp only [entryB, shift180_div, shift180_mod, gx, gxInv, Nat.add_zero]
  have hur : r.val / 12 < 15 := by have := r.isLt; omega
  have huc : c.val / 12 < 15 := by have := c.isLt; omega
  have hvr : r.val % 12 < 12 := Nat.mod_lt _ (by decide)
  have hvc : c.val % 12 < 12 := Nat.mod_lt _ (by decide)
  rw [Nat.mod_eq_of_lt hvr, Nat.mod_eq_of_lt hvc]
  have h0 : ((c.val / 12 + 1) % 15 == r.val / 12) = (c.val / 12 == (r.val / 12 + 14) % 15) := by
    have := eq_mod15_shift (c.val / 12) (r.val / 12) 0 huc hur
    simpa [Nat.mod_eq_of_lt hur, Nat.mod_eq_of_lt (Nat.mod_lt (r.val / 12 + 14) (by decide : 0 < 15))] using this
  have h2 := eq_mod15_shift (c.val / 12) (r.val / 12) 2 huc hur
  have h4 := eq_mod15_shift (c.val / 12) (r.val / 12) 4 huc hur
  rw [h0, h2, h4]

theorem entryA_gen_y (r c : Fin 180) :
    entryA r (shift180 gy.1 gy.2 c) = entryA (shift180 gyInv.1 gyInv.2 r) c := by
  simp only [entryA, shift180_div, shift180_mod, gy, gyInv, Nat.add_zero]
  have hur : r.val / 12 < 15 := by have := r.isLt; omega
  have huc : c.val / 12 < 15 := by have := c.isLt; omega
  have hvr : r.val % 12 < 12 := Nat.mod_lt _ (by decide)
  have hvc : c.val % 12 < 12 := Nat.mod_lt _ (by decide)
  rw [Nat.mod_eq_of_lt hur, Nat.mod_eq_of_lt huc]
  have h0 : ((c.val % 12 + 1) % 12 == r.val % 12) = (c.val % 12 == (r.val % 12 + 11) % 12) := by
    have := eq_mod12_shift (c.val % 12) (r.val % 12) 0 hvc hvr
    simpa [Nat.mod_eq_of_lt hvr, Nat.mod_eq_of_lt (Nat.mod_lt (r.val % 12 + 11) (by decide : 0 < 12))] using this
  have h2 := eq_mod12_shift (c.val % 12) (r.val % 12) 2 hvc hvr
  have h4 := eq_mod12_shift (c.val % 12) (r.val % 12) 4 hvc hvr
  rw [h0, h2, h4]

theorem entryB_gen_y (r c : Fin 180) :
    entryB r (shift180 gy.1 gy.2 c) = entryB (shift180 gyInv.1 gyInv.2 r) c := by
  simp only [entryB, shift180_div, shift180_mod, gy, gyInv, Nat.add_zero]
  have hur : r.val / 12 < 15 := by have := r.isLt; omega
  have huc : c.val / 12 < 15 := by have := c.isLt; omega
  have hvr : r.val % 12 < 12 := Nat.mod_lt _ (by decide)
  have hvc : c.val % 12 < 12 := Nat.mod_lt _ (by decide)
  rw [Nat.mod_eq_of_lt hur, Nat.mod_eq_of_lt huc]
  have h0 : ((c.val % 12 + 1) % 12 == r.val % 12) = (c.val % 12 == (r.val % 12 + 11) % 12) := by
    have := eq_mod12_shift (c.val % 12) (r.val % 12) 0 hvc hvr
    simpa [Nat.mod_eq_of_lt hvr, Nat.mod_eq_of_lt (Nat.mod_lt (r.val % 12 + 11) (by decide : 0 < 12))] using this
  have h6 := eq_mod12_shift (c.val % 12) (r.val % 12) 6 hvc hvr
  rw [h0, h6]

theorem entryA_T_gen_x (r c : Fin 180) :
    entryA (shift180 gx.1 gx.2 c) r = entryA c (shift180 gxInv.1 gxInv.2 r) := by
  simp only [entryA, shift180_div, shift180_mod, gx, gxInv, Nat.add_zero]
  have hur : r.val / 12 < 15 := by have := r.isLt; omega
  have huc : c.val / 12 < 15 := by have := c.isLt; omega
  have hvr : r.val % 12 < 12 := Nat.mod_lt _ (by decide)
  have hvc : c.val % 12 < 12 := Nat.mod_lt _ (by decide)
  rw [Nat.mod_eq_of_lt hvr, Nat.mod_eq_of_lt hvc]
  have h0 : (r.val / 12 == (c.val / 12 + 1) % 15) = ((r.val / 12 + 14) % 15 == c.val / 12) := by
    have := eq_mod15_shift_rev (r.val / 12) (c.val / 12) 0 hur huc
    simpa [Nat.mod_eq_of_lt huc, Nat.mod_eq_of_lt (Nat.mod_lt (c.val / 12 + 1) (by decide : 0 < 15))] using this
  have h3 := eq_mod15_shift_rev (r.val / 12) (c.val / 12) 3 hur huc
  rw [h0, h3]

theorem entryB_T_gen_x (r c : Fin 180) :
    entryB (shift180 gx.1 gx.2 c) r = entryB c (shift180 gxInv.1 gxInv.2 r) := by
  simp only [entryB, shift180_div, shift180_mod, gx, gxInv, Nat.add_zero]
  have hur : r.val / 12 < 15 := by have := r.isLt; omega
  have huc : c.val / 12 < 15 := by have := c.isLt; omega
  have hvr : r.val % 12 < 12 := Nat.mod_lt _ (by decide)
  have hvc : c.val % 12 < 12 := Nat.mod_lt _ (by decide)
  rw [Nat.mod_eq_of_lt hvr, Nat.mod_eq_of_lt hvc]
  have h0 : (r.val / 12 == (c.val / 12 + 1) % 15) = ((r.val / 12 + 14) % 15 == c.val / 12) := by
    have := eq_mod15_shift_rev (r.val / 12) (c.val / 12) 0 hur huc
    simpa [Nat.mod_eq_of_lt huc, Nat.mod_eq_of_lt (Nat.mod_lt (c.val / 12 + 1) (by decide : 0 < 15))] using this
  have h2 := eq_mod15_shift_rev (r.val / 12) (c.val / 12) 2 hur huc
  have h4 := eq_mod15_shift_rev (r.val / 12) (c.val / 12) 4 hur huc
  rw [h0, h2, h4]

theorem entryA_T_gen_y (r c : Fin 180) :
    entryA (shift180 gy.1 gy.2 c) r = entryA c (shift180 gyInv.1 gyInv.2 r) := by
  simp only [entryA, shift180_div, shift180_mod, gy, gyInv, Nat.add_zero]
  have hur : r.val / 12 < 15 := by have := r.isLt; omega
  have huc : c.val / 12 < 15 := by have := c.isLt; omega
  have hvr : r.val % 12 < 12 := Nat.mod_lt _ (by decide)
  have hvc : c.val % 12 < 12 := Nat.mod_lt _ (by decide)
  rw [Nat.mod_eq_of_lt hur, Nat.mod_eq_of_lt huc]
  have h0 : (r.val % 12 == (c.val % 12 + 1) % 12) = ((r.val % 12 + 11) % 12 == c.val % 12) := by
    have := eq_mod12_shift_rev (r.val % 12) (c.val % 12) 0 hvr hvc
    simpa [Nat.mod_eq_of_lt hvc, Nat.mod_eq_of_lt (Nat.mod_lt (c.val % 12 + 1) (by decide : 0 < 12))] using this
  have h2 := eq_mod12_shift_rev (r.val % 12) (c.val % 12) 2 hvr hvc
  have h4 := eq_mod12_shift_rev (r.val % 12) (c.val % 12) 4 hvr hvc
  rw [h0, h2, h4]

theorem entryB_T_gen_y (r c : Fin 180) :
    entryB (shift180 gy.1 gy.2 c) r = entryB c (shift180 gyInv.1 gyInv.2 r) := by
  simp only [entryB, shift180_div, shift180_mod, gy, gyInv, Nat.add_zero]
  have hur : r.val / 12 < 15 := by have := r.isLt; omega
  have huc : c.val / 12 < 15 := by have := c.isLt; omega
  have hvr : r.val % 12 < 12 := Nat.mod_lt _ (by decide)
  have hvc : c.val % 12 < 12 := Nat.mod_lt _ (by decide)
  rw [Nat.mod_eq_of_lt hur, Nat.mod_eq_of_lt huc]
  have h0 : (r.val % 12 == (c.val % 12 + 1) % 12) = ((r.val % 12 + 11) % 12 == c.val % 12) := by
    have := eq_mod12_shift_rev (r.val % 12) (c.val % 12) 0 hvr hvc
    simpa [Nat.mod_eq_of_lt hvc, Nat.mod_eq_of_lt (Nat.mod_lt (c.val % 12 + 1) (by decide : 0 < 12))] using this
  have h6 := eq_mod12_shift_rev (r.val % 12) (c.val % 12) 6 hvr hvc
  rw [h0, h6]

/-- Exact Z_15 x Z_12 generator permutation invariance for H_X = [A | B] and H_Z = [B^T | A^T]. -/
theorem hx_gen_x_invariance (r : Fin 180) (c : Fin 360) :
    entryHX r (shift360 gx.1 gx.2 c) = entryHX (shift180 gxInv.1 gxInv.2 r) c := by
  unfold entryHX shift360
  by_cases hc : c.val < 180
  · simp only [hc, ↓reduceDIte]
    have hs : (shift180 gx.1 gx.2 ⟨c.val, hc⟩).val < 180 := (shift180 gx.1 gx.2 ⟨c.val, hc⟩).isLt
    simp only [hs, ↓reduceDIte]
    exact entryA_gen_x r ⟨c.val, hc⟩
  · simp only [hc, ↓reduceDIte]
    have hs : ¬ (180 + (shift180 gx.1 gx.2 ⟨c.val - 180, by have := c.isLt; omega⟩).val < 180) := by omega
    simp only [hs, ↓reduceDIte, Nat.add_sub_cancel_left]
    exact entryB_gen_x r ⟨c.val - 180, by have := c.isLt; omega⟩

theorem hx_gen_y_invariance (r : Fin 180) (c : Fin 360) :
    entryHX r (shift360 gy.1 gy.2 c) = entryHX (shift180 gyInv.1 gyInv.2 r) c := by
  unfold entryHX shift360
  by_cases hc : c.val < 180
  · simp only [hc, ↓reduceDIte]
    have hs : (shift180 gy.1 gy.2 ⟨c.val, hc⟩).val < 180 := (shift180 gy.1 gy.2 ⟨c.val, hc⟩).isLt
    simp only [hs, ↓reduceDIte]
    exact entryA_gen_y r ⟨c.val, hc⟩
  · simp only [hc, ↓reduceDIte]
    have hs : ¬ (180 + (shift180 gy.1 gy.2 ⟨c.val - 180, by have := c.isLt; omega⟩).val < 180) := by omega
    simp only [hs, ↓reduceDIte, Nat.add_sub_cancel_left]
    exact entryB_gen_y r ⟨c.val - 180, by have := c.isLt; omega⟩

theorem hz_gen_x_invariance (r : Fin 180) (c : Fin 360) :
    entryHZ r (shift360 gx.1 gx.2 c) = entryHZ (shift180 gxInv.1 gxInv.2 r) c := by
  unfold entryHZ shift360
  by_cases hc : c.val < 180
  · simp only [hc, ↓reduceDIte]
    have hs : (shift180 gx.1 gx.2 ⟨c.val, hc⟩).val < 180 := (shift180 gx.1 gx.2 ⟨c.val, hc⟩).isLt
    simp only [hs, ↓reduceDIte]
    exact entryB_T_gen_x r ⟨c.val, hc⟩
  · simp only [hc, ↓reduceDIte]
    have hs : ¬ (180 + (shift180 gx.1 gx.2 ⟨c.val - 180, by have := c.isLt; omega⟩).val < 180) := by omega
    simp only [hs, ↓reduceDIte, Nat.add_sub_cancel_left]
    exact entryA_T_gen_x r ⟨c.val - 180, by have := c.isLt; omega⟩

theorem hz_gen_y_invariance (r : Fin 180) (c : Fin 360) :
    entryHZ r (shift360 gy.1 gy.2 c) = entryHZ (shift180 gyInv.1 gyInv.2 r) c := by
  unfold entryHZ shift360
  by_cases hc : c.val < 180
  · simp only [hc, ↓reduceDIte]
    have hs : (shift180 gy.1 gy.2 ⟨c.val, hc⟩).val < 180 := (shift180 gy.1 gy.2 ⟨c.val, hc⟩).isLt
    simp only [hs, ↓reduceDIte]
    exact entryB_T_gen_y r ⟨c.val, hc⟩
  · simp only [hc, ↓reduceDIte]
    have hs : ¬ (180 + (shift180 gy.1 gy.2 ⟨c.val - 180, by have := c.isLt; omega⟩).val < 180) := by omega
    simp only [hs, ↓reduceDIte, Nat.add_sub_cancel_left]
    exact entryA_T_gen_y r ⟨c.val - 180, by have := c.isLt; omega⟩

/-- Finite `decide` check of generator permutation orders (x^15 = id, y^12 = id, xy = yx) on all 180 block cells. -/
def checkGenCommute : Bool :=
  (List.finRange 180).all fun r =>
    shift180 gx.1 gx.2 (shift180 gy.1 gy.2 r) == shift180 gy.1 gy.2 (shift180 gx.1 gx.2 r)

def checkGenInverses : Bool :=
  (List.finRange 180).all fun r =>
    shift180 gx.1 gx.2 (shift180 gxInv.1 gxInv.2 r) == r &&
    shift180 gy.1 gy.2 (shift180 gyInv.1 gyInv.2 r) == r

theorem gen_commute_decide : checkGenCommute = true := by decide
theorem gen_inverses_decide : checkGenInverses = true := by decide

/-- Shift action on binary vectors v : Fin 360 -> Bool. -/
def translateVec (dx : Fin 15) (dy : Fin 12) (v : Fin 360 → Bool) : Fin 360 → Bool :=
  fun c => v (shift360 dx dy c)

/-- Anchored case predicate: either L[0] = 1, or (L[*] = 0 and R[0] = 1). -/
def isAnchored (w : Fin 360 → Bool) : Prop :=
  w ⟨0, by decide⟩ = true ∨
  ((∀ i : Fin 180, w ⟨i.val, by have := i.isLt; omega⟩ = false) ∧ w ⟨180, by decide⟩ = true)

private theorem shift180_zero (idx : Fin 180) :
    shift180 ⟨idx.val / 12, by have := idx.isLt; omega⟩ ⟨idx.val % 12, by omega⟩ ⟨0, by decide⟩ = idx := by
  apply Fin.ext
  simp only [shift180]
  have hlt := idx.isLt
  omega

/-- Structural covering theorem for Z_15 x Z_12 anchoring:
    every nonzero binary vector v : Fin 360 -> Bool has a Z_15 x Z_12 translate
    satisfying either Case L0 (w[L,0]=1) or Case R0 (w[L,*]=0 ∧ w[R,0]=1). -/
theorem anchored_covering (v : Fin 360 → Bool) (h : ∃ c : Fin 360, v c = true) :
    ∃ (dx : Fin 15) (dy : Fin 12), isAnchored (translateVec dx dy v) := by
  by_cases hL : ∃ i : Fin 180, v ⟨i.val, by have := i.isLt; omega⟩ = true
  · rcases hL with ⟨i, hi⟩
    let dx : Fin 15 := ⟨i.val / 12, by have := i.isLt; omega⟩
    let dy : Fin 12 := ⟨i.val % 12, by omega⟩
    refine ⟨dx, dy, Or.inl ?_⟩
    have hidx : shift360 dx dy ⟨0, by decide⟩ = ⟨i.val, by have := i.isLt; omega⟩ := by
      apply Fin.ext
      simp only [shift360, show (0 : Nat) < 180 by decide, ↓reduceDIte]
      exact congrArg Fin.val (shift180_zero i)
    show v (shift360 dx dy ⟨0, by decide⟩) = true
    rw [hidx]
    exact hi
  · rcases h with ⟨c, hc⟩
    have hc_ge : ¬ (c.val < 180) := by
      intro hlt
      exact hL ⟨⟨c.val, hlt⟩, hc⟩
    let j : Fin 180 := ⟨c.val - 180, by have := c.isLt; omega⟩
    let dx : Fin 15 := ⟨j.val / 12, by have := j.isLt; omega⟩
    let dy : Fin 12 := ⟨j.val % 12, by omega⟩
    refine ⟨dx, dy, Or.inr ⟨?_, ?_⟩⟩
    · intro i
      show v (shift360 dx dy ⟨i.val, by have := i.isLt; omega⟩) = false
      let s := shift180 dx dy i
      have hidx : shift360 dx dy ⟨i.val, by have := i.isLt; omega⟩ = ⟨s.val, by have := s.isLt; omega⟩ := by
        apply Fin.ext
        simp only [shift360, i.isLt, ↓reduceDIte]
        rfl
      rw [hidx]
      cases hv : v ⟨s.val, by have := s.isLt; omega⟩
      · rfl
      · exact absurd ⟨s, hv⟩ hL
    · show v (shift360 dx dy ⟨180, by decide⟩) = true
      have hidx : shift360 dx dy ⟨180, by decide⟩ = c := by
        apply Fin.ext
        simp only [shift360, show ¬ ((180 : Nat) < 180) by decide, ↓reduceDIte]
        have h1 : (shift180 dx dy ⟨0, by decide⟩).val = j.val := congrArg Fin.val (shift180_zero j)
        have h2 : j.val = c.val - 180 := rfl
        have h3 : (180 : Nat) - 180 = 0 := rfl
        change 180 + (shift180 dx dy ⟨0, by decide⟩).val = c.val
        omega
      rw [hidx]
      exact hc

#print axioms hx_gen_x_invariance
#print axioms hx_gen_y_invariance
#print axioms hz_gen_x_invariance
#print axioms hz_gen_y_invariance
#print axioms gen_commute_decide
#print axioms gen_inverses_decide
#print axioms anchored_covering

/-!
## Semantic Bridge: Full Z_15 x Z_12 Equivariance, Weight/Kernel/Stabilizer Preservation,
Non-Vacuity of `isAnchored`, and End-to-End Anchored Distance Reduction.
-/

/-- Group negation in Z_15 and Z_12. -/
def neg15 (dx : Fin 15) : Fin 15 :=
  ⟨(15 - dx.val) % 15, Nat.mod_lt _ (by decide)⟩

def neg12 (dy : Fin 12) : Fin 12 :=
  ⟨(12 - dy.val) % 12, Nat.mod_lt _ (by decide)⟩

private theorem eq_mod15_general (a b d k : Nat) (ha : a < 15) (_hb : b < 15) (hd : d < 15) :
    ((a + d) % 15 == (b + k) % 15) = (a == ((b + (15 - d) % 15) % 15 + k) % 15) := by
  cases h1 : ((a + d) % 15 == (b + k) % 15) <;> cases h2 : (a == ((b + (15 - d) % 15) % 15 + k) % 15)
  · rfl
  · exfalso
    have heq1 : (a + d) % 15 ≠ (b + k) % 15 := by simpa using h1
    have heq2 : a = ((b + (15 - d) % 15) % 15 + k) % 15 := eq_of_beq h2
    omega
  · exfalso
    have heq1 : (a + d) % 15 = (b + k) % 15 := eq_of_beq h1
    have heq2 : a ≠ ((b + (15 - d) % 15) % 15 + k) % 15 := by simpa using h2
    omega
  · rfl

private theorem eq_mod12_general (a b d k : Nat) (ha : a < 12) (_hb : b < 12) (hd : d < 12) :
    ((a + d) % 12 == (b + k) % 12) = (a == ((b + (12 - d) % 12) % 12 + k) % 12) := by
  cases h1 : ((a + d) % 12 == (b + k) % 12) <;> cases h2 : (a == ((b + (12 - d) % 12) % 12 + k) % 12)
  · rfl
  · exfalso
    have heq1 : (a + d) % 12 ≠ (b + k) % 12 := by simpa using h1
    have heq2 : a = ((b + (12 - d) % 12) % 12 + k) % 12 := eq_of_beq h2
    omega
  · exfalso
    have heq1 : (a + d) % 12 = (b + k) % 12 := eq_of_beq h1
    have heq2 : a ≠ ((b + (12 - d) % 12) % 12 + k) % 12 := by simpa using h2
    omega
  · rfl

private theorem eq_mod15_general_rev (a b d k : Nat) (ha : a < 15) (_hb : b < 15) (hd : d < 15) :
    (a == ((b + d) % 15 + k) % 15) = ((a + (15 - d) % 15) % 15 == (b + k) % 15) := by
  cases h1 : (a == ((b + d) % 15 + k) % 15) <;> cases h2 : ((a + (15 - d) % 15) % 15 == (b + k) % 15)
  · rfl
  · exfalso
    have heq1 : a ≠ ((b + d) % 15 + k) % 15 := by simpa using h1
    have heq2 : (a + (15 - d) % 15) % 15 = (b + k) % 15 := eq_of_beq h2
    omega
  · exfalso
    have heq1 : a = ((b + d) % 15 + k) % 15 := eq_of_beq h1
    have heq2 : (a + (15 - d) % 15) % 15 ≠ (b + k) % 15 := by simpa using h2
    omega
  · rfl

private theorem eq_mod12_general_rev (a b d k : Nat) (ha : a < 12) (_hb : b < 12) (hd : d < 12) :
    (a == ((b + d) % 12 + k) % 12) = ((a + (12 - d) % 12) % 12 == (b + k) % 12) := by
  cases h1 : (a == ((b + d) % 12 + k) % 12) <;> cases h2 : ((a + (12 - d) % 12) % 12 == (b + k) % 12)
  · rfl
  · exfalso
    have heq1 : a ≠ ((b + d) % 12 + k) % 12 := by simpa using h1
    have heq2 : (a + (12 - d) % 12) % 12 = (b + k) % 12 := eq_of_beq h2
    omega
  · exfalso
    have heq1 : a = ((b + d) % 12 + k) % 12 := eq_of_beq h1
    have heq2 : (a + (12 - d) % 12) % 12 ≠ (b + k) % 12 := by simpa using h2
    omega
  · rfl

/-- Full Z_15 x Z_12 invariance (all 180 group elements) for entryA, entryB, entryHX, entryHZ. -/
theorem entryA_shift (dx : Fin 15) (dy : Fin 12) (r c : Fin 180) :
    entryA r (shift180 dx dy c) = entryA (shift180 (neg15 dx) (neg12 dy) r) c := by
  simp only [entryA, shift180_div, shift180_mod, neg15, neg12]
  have hur : r.val / 12 < 15 := by have := r.isLt; omega
  have huc : c.val / 12 < 15 := by have := c.isLt; omega
  have hvr : r.val % 12 < 12 := Nat.mod_lt _ (by decide)
  have hvc : c.val % 12 < 12 := Nat.mod_lt _ (by decide)
  have h0u : ((c.val / 12 + dx.val) % 15 == r.val / 12) = (c.val / 12 == (r.val / 12 + (15 - dx.val) % 15) % 15) := by
    have := eq_mod15_general (c.val / 12) (r.val / 12) dx.val 0 huc hur dx.isLt
    simpa [Nat.mod_eq_of_lt hur, Nat.mod_eq_of_lt (Nat.mod_lt (r.val / 12 + (15 - dx.val) % 15) (by decide : 0 < 15))] using this
  have h3u := eq_mod15_general (c.val / 12) (r.val / 12) dx.val 3 huc hur dx.isLt
  have h0v : ((c.val % 12 + dy.val) % 12 == r.val % 12) = (c.val % 12 == (r.val % 12 + (12 - dy.val) % 12) % 12) := by
    have := eq_mod12_general (c.val % 12) (r.val % 12) dy.val 0 hvc hvr dy.isLt
    simpa [Nat.mod_eq_of_lt hvr, Nat.mod_eq_of_lt (Nat.mod_lt (r.val % 12 + (12 - dy.val) % 12) (by decide : 0 < 12))] using this
  have h2v := eq_mod12_general (c.val % 12) (r.val % 12) dy.val 2 hvc hvr dy.isLt
  have h4v := eq_mod12_general (c.val % 12) (r.val % 12) dy.val 4 hvc hvr dy.isLt
  rw [h0u, h3u, h0v, h2v, h4v]

theorem entryB_shift (dx : Fin 15) (dy : Fin 12) (r c : Fin 180) :
    entryB r (shift180 dx dy c) = entryB (shift180 (neg15 dx) (neg12 dy) r) c := by
  simp only [entryB, shift180_div, shift180_mod, neg15, neg12]
  have hur : r.val / 12 < 15 := by have := r.isLt; omega
  have huc : c.val / 12 < 15 := by have := c.isLt; omega
  have hvr : r.val % 12 < 12 := Nat.mod_lt _ (by decide)
  have hvc : c.val % 12 < 12 := Nat.mod_lt _ (by decide)
  have h0u : ((c.val / 12 + dx.val) % 15 == r.val / 12) = (c.val / 12 == (r.val / 12 + (15 - dx.val) % 15) % 15) := by
    have := eq_mod15_general (c.val / 12) (r.val / 12) dx.val 0 huc hur dx.isLt
    simpa [Nat.mod_eq_of_lt hur, Nat.mod_eq_of_lt (Nat.mod_lt (r.val / 12 + (15 - dx.val) % 15) (by decide : 0 < 15))] using this
  have h2u := eq_mod15_general (c.val / 12) (r.val / 12) dx.val 2 huc hur dx.isLt
  have h4u := eq_mod15_general (c.val / 12) (r.val / 12) dx.val 4 huc hur dx.isLt
  have h0v : ((c.val % 12 + dy.val) % 12 == r.val % 12) = (c.val % 12 == (r.val % 12 + (12 - dy.val) % 12) % 12) := by
    have := eq_mod12_general (c.val % 12) (r.val % 12) dy.val 0 hvc hvr dy.isLt
    simpa [Nat.mod_eq_of_lt hvr, Nat.mod_eq_of_lt (Nat.mod_lt (r.val % 12 + (12 - dy.val) % 12) (by decide : 0 < 12))] using this
  have h6v := eq_mod12_general (c.val % 12) (r.val % 12) dy.val 6 hvc hvr dy.isLt
  rw [h0u, h2u, h4u, h0v, h6v]

theorem entryA_T_shift (dx : Fin 15) (dy : Fin 12) (r c : Fin 180) :
    entryA (shift180 dx dy c) r = entryA c (shift180 (neg15 dx) (neg12 dy) r) := by
  simp only [entryA, shift180_div, shift180_mod, neg15, neg12]
  have hur : r.val / 12 < 15 := by have := r.isLt; omega
  have huc : c.val / 12 < 15 := by have := c.isLt; omega
  have hvr : r.val % 12 < 12 := Nat.mod_lt _ (by decide)
  have hvc : c.val % 12 < 12 := Nat.mod_lt _ (by decide)
  have h0u : (r.val / 12 == (c.val / 12 + dx.val) % 15) = ((r.val / 12 + (15 - dx.val) % 15) % 15 == c.val / 12) := by
    have := eq_mod15_general_rev (r.val / 12) (c.val / 12) dx.val 0 hur huc dx.isLt
    simpa [Nat.mod_eq_of_lt huc, Nat.mod_eq_of_lt (Nat.mod_lt (c.val / 12 + dx.val) (by decide : 0 < 15))] using this
  have h3u := eq_mod15_general_rev (r.val / 12) (c.val / 12) dx.val 3 hur huc dx.isLt
  have h0v : (r.val % 12 == (c.val % 12 + dy.val) % 12) = ((r.val % 12 + (12 - dy.val) % 12) % 12 == c.val % 12) := by
    have := eq_mod12_general_rev (r.val % 12) (c.val % 12) dy.val 0 hvr hvc dy.isLt
    simpa [Nat.mod_eq_of_lt hvc, Nat.mod_eq_of_lt (Nat.mod_lt (c.val % 12 + dy.val) (by decide : 0 < 12))] using this
  have h2v := eq_mod12_general_rev (r.val % 12) (c.val % 12) dy.val 2 hvr hvc dy.isLt
  have h4v := eq_mod12_general_rev (r.val % 12) (c.val % 12) dy.val 4 hvr hvc dy.isLt
  rw [h0u, h3u, h0v, h2v, h4v]

theorem entryB_T_shift (dx : Fin 15) (dy : Fin 12) (r c : Fin 180) :
    entryB (shift180 dx dy c) r = entryB c (shift180 (neg15 dx) (neg12 dy) r) := by
  simp only [entryB, shift180_div, shift180_mod, neg15, neg12]
  have hur : r.val / 12 < 15 := by have := r.isLt; omega
  have huc : c.val / 12 < 15 := by have := c.isLt; omega
  have hvr : r.val % 12 < 12 := Nat.mod_lt _ (by decide)
  have hvc : c.val % 12 < 12 := Nat.mod_lt _ (by decide)
  have h0u : (r.val / 12 == (c.val / 12 + dx.val) % 15) = ((r.val / 12 + (15 - dx.val) % 15) % 15 == c.val / 12) := by
    have := eq_mod15_general_rev (r.val / 12) (c.val / 12) dx.val 0 hur huc dx.isLt
    simpa [Nat.mod_eq_of_lt huc, Nat.mod_eq_of_lt (Nat.mod_lt (c.val / 12 + dx.val) (by decide : 0 < 15))] using this
  have h2u := eq_mod15_general_rev (r.val / 12) (c.val / 12) dx.val 2 hur huc dx.isLt
  have h4u := eq_mod15_general_rev (r.val / 12) (c.val / 12) dx.val 4 hur huc dx.isLt
  have h0v : (r.val % 12 == (c.val % 12 + dy.val) % 12) = ((r.val % 12 + (12 - dy.val) % 12) % 12 == c.val % 12) := by
    have := eq_mod12_general_rev (r.val % 12) (c.val % 12) dy.val 0 hvr hvc dy.isLt
    simpa [Nat.mod_eq_of_lt hvc, Nat.mod_eq_of_lt (Nat.mod_lt (c.val % 12 + dy.val) (by decide : 0 < 12))] using this
  have h6v := eq_mod12_general_rev (r.val % 12) (c.val % 12) dy.val 6 hvr hvc dy.isLt
  rw [h0u, h2u, h4u, h0v, h6v]

theorem hx_shift_invariance (dx : Fin 15) (dy : Fin 12) (r : Fin 180) (c : Fin 360) :
    entryHX r (shift360 dx dy c) = entryHX (shift180 (neg15 dx) (neg12 dy) r) c := by
  unfold entryHX shift360
  by_cases hc : c.val < 180
  · simp only [hc, ↓reduceDIte]
    have hs : (shift180 dx dy ⟨c.val, hc⟩).val < 180 := (shift180 dx dy ⟨c.val, hc⟩).isLt
    simp only [hs, ↓reduceDIte]
    exact entryA_shift dx dy r ⟨c.val, hc⟩
  · simp only [hc, ↓reduceDIte]
    have hs : ¬ (180 + (shift180 dx dy ⟨c.val - 180, by have := c.isLt; omega⟩).val < 180) := by omega
    simp only [hs, ↓reduceDIte, Nat.add_sub_cancel_left]
    exact entryB_shift dx dy r ⟨c.val - 180, by have := c.isLt; omega⟩

theorem hz_shift_invariance (dx : Fin 15) (dy : Fin 12) (r : Fin 180) (c : Fin 360) :
    entryHZ r (shift360 dx dy c) = entryHZ (shift180 (neg15 dx) (neg12 dy) r) c := by
  unfold entryHZ shift360
  by_cases hc : c.val < 180
  · simp only [hc, ↓reduceDIte]
    have hs : (shift180 dx dy ⟨c.val, hc⟩).val < 180 := (shift180 dx dy ⟨c.val, hc⟩).isLt
    simp only [hs, ↓reduceDIte]
    exact entryB_T_shift dx dy r ⟨c.val, hc⟩
  · simp only [hc, ↓reduceDIte]
    have hs : ¬ (180 + (shift180 dx dy ⟨c.val - 180, by have := c.isLt; omega⟩).val < 180) := by omega
    simp only [hs, ↓reduceDIte, Nat.add_sub_cancel_left]
    exact entryA_T_shift dx dy r ⟨c.val - 180, by have := c.isLt; omega⟩

theorem shift180_inv_left (dx : Fin 15) (dy : Fin 12) (idx : Fin 180) :
    shift180 (neg15 dx) (neg12 dy) (shift180 dx dy idx) = idx := by
  apply Fin.ext
  simp only [shift180, neg15, neg12]
  have h1 := idx.isLt
  have h2 := dx.isLt
  have h3 := dy.isLt
  have hv : (idx.val % 12 + dy.val) % 12 < 12 := Nat.mod_lt _ (by decide)
  omega

theorem shift180_inv_right (dx : Fin 15) (dy : Fin 12) (idx : Fin 180) :
    shift180 dx dy (shift180 (neg15 dx) (neg12 dy) idx) = idx := by
  apply Fin.ext
  simp only [shift180, neg15, neg12]
  have h1 := idx.isLt
  have h2 := dx.isLt
  have h3 := dy.isLt
  have hv : (idx.val % 12 + (12 - dy.val) % 12) % 12 < 12 := Nat.mod_lt _ (by decide)
  omega

theorem shift360_inv_left (dx : Fin 15) (dy : Fin 12) (c : Fin 360) :
    shift360 (neg15 dx) (neg12 dy) (shift360 dx dy c) = c := by
  unfold shift360
  by_cases hc : c.val < 180
  · simp only [hc, ↓reduceDIte]
    have hs : (shift180 dx dy ⟨c.val, hc⟩).val < 180 := (shift180 dx dy ⟨c.val, hc⟩).isLt
    simp only [hs, ↓reduceDIte]
    apply Fin.ext
    change (shift180 (neg15 dx) (neg12 dy) (shift180 dx dy ⟨c.val, hc⟩)).val = c.val
    exact congrArg Fin.val (shift180_inv_left dx dy ⟨c.val, hc⟩)
  · simp only [hc, ↓reduceDIte]
    have hs : ¬ (180 + (shift180 dx dy ⟨c.val - 180, by have := c.isLt; omega⟩).val < 180) := by omega
    simp only [hs, ↓reduceDIte, Nat.add_sub_cancel_left]
    apply Fin.ext
    have h := congrArg Fin.val (shift180_inv_left dx dy ⟨c.val - 180, by have := c.isLt; omega⟩)
    dsimp at h ⊢
    omega

theorem shift360_inv_right (dx : Fin 15) (dy : Fin 12) (c : Fin 360) :
    shift360 dx dy (shift360 (neg15 dx) (neg12 dy) c) = c := by
  unfold shift360
  by_cases hc : c.val < 180
  · simp only [hc, ↓reduceDIte]
    have hs : (shift180 (neg15 dx) (neg12 dy) ⟨c.val, hc⟩).val < 180 := (shift180 (neg15 dx) (neg12 dy) ⟨c.val, hc⟩).isLt
    simp only [hs, ↓reduceDIte]
    apply Fin.ext
    change (shift180 dx dy (shift180 (neg15 dx) (neg12 dy) ⟨c.val, hc⟩)).val = c.val
    exact congrArg Fin.val (shift180_inv_right dx dy ⟨c.val, hc⟩)
  · simp only [hc, ↓reduceDIte]
    have hs : ¬ (180 + (shift180 (neg15 dx) (neg12 dy) ⟨c.val - 180, by have := c.isLt; omega⟩).val < 180) := by omega
    simp only [hs, ↓reduceDIte, Nat.add_sub_cancel_left]
    apply Fin.ext
    have h := congrArg Fin.val (shift180_inv_right dx dy ⟨c.val - 180, by have := c.isLt; omega⟩)
    dsimp at h ⊢
    omega

/-! Generic Init-only permutation invariance for Nat addition and Bool XOR over Nodup lists. -/
private def sumNat (l : List Nat) : Nat := l.foldr (· + ·) 0
private def xorBool (l : List Bool) : Bool := l.foldr xor false

private theorem sumNat_append (a b : List Nat) : sumNat (a ++ b) = sumNat a + sumNat b := by
  induction a with
  | nil => simp [sumNat]
  | cons x xs ih =>
    simp only [List.cons_append, sumNat, List.foldr_cons]
    change x + sumNat (xs ++ b) = x + sumNat xs + sumNat b
    rw [ih, Nat.add_assoc]

private theorem xorBool_append (a b : List Bool) : xorBool (a ++ b) = xor (xorBool a) (xorBool b) := by
  induction a with
  | nil => simp [xorBool]
  | cons x xs ih =>
    simp only [List.cons_append, xorBool, List.foldr_cons]
    change xor x (xorBool (xs ++ b)) = xor (xor x (xorBool xs)) (xorBool b)
    rw [ih]
    cases x <;> cases xorBool xs <;> cases xorBool b <;> rfl

private theorem nodup_remove_eq {α : Type} {a : α} {tl pre post : List α}
    (h1 : (a :: tl).Nodup) (h2 : (pre ++ a :: post).Nodup)
    (heq : ∀ x, x ∈ a :: tl ↔ x ∈ pre ++ a :: post) :
    tl.Nodup ∧ (pre ++ post).Nodup ∧ (∀ x, x ∈ tl ↔ x ∈ pre ++ post) := by
  have ha_not_tl : a ∉ tl := (List.nodup_cons.mp h1).1
  have htl : tl.Nodup := (List.nodup_cons.mp h1).2
  have hpre_post : (pre ++ post).Nodup := by
    rw [List.nodup_append] at h2 ⊢
    rcases h2 with ⟨hpre, hapost, hdisj⟩
    refine ⟨hpre, (List.nodup_cons.mp hapost).2, ?_⟩
    intro x hx y hy
    exact hdisj x hx y (List.mem_cons_of_mem a hy)
  have ha_not_pre_post : a ∉ pre ++ post := by
    intro hmem
    rw [List.nodup_append] at h2
    rcases h2 with ⟨_, hapost, hdisj⟩
    rcases List.mem_append.mp hmem with hp | hq
    · exact hdisj a hp a (List.mem_cons_self ..) rfl
    · exact (List.nodup_cons.mp hapost).1 hq
  refine ⟨htl, hpre_post, ?_⟩
  intro x
  constructor
  · intro hx
    have hne : x ≠ a := fun h => ha_not_tl (h ▸ hx)
    have hmem := (heq x).mp (List.mem_cons_of_mem a hx)
    rcases List.mem_append.mp hmem with hp | hq
    · exact List.mem_append_left post hp
    · rcases List.mem_cons.mp hq with rfl | hq'
      · exact absurd rfl hne
      · exact List.mem_append_right pre hq'
  · intro hx
    have hne : x ≠ a := fun h => ha_not_pre_post (h ▸ hx)
    have hmem : x ∈ pre ++ a :: post := by
      rcases List.mem_append.mp hx with hp | hq
      · exact List.mem_append_left (a :: post) hp
      · exact List.mem_append_right pre (List.mem_cons_of_mem a hq)
    rcases List.mem_cons.mp ((heq x).mpr hmem) with rfl | htl'
    · exact absurd rfl hne
    · exact htl'

private theorem sumNat_nodup_eq {α : Type} (f : α → Nat) :
    ∀ (l1 l2 : List α), l1.Nodup → l2.Nodup → (∀ x, x ∈ l1 ↔ x ∈ l2) →
      sumNat (l1.map f) = sumNat (l2.map f) := by
  intro l1
  induction l1 with
  | nil =>
    intro l2 _ _ heq
    cases l2 with
    | nil => rfl
    | cons b bs =>
      have : b ∈ ([] : List α) := (heq b).mpr (List.mem_cons_self ..)
      cases this
  | cons a tl ih =>
    intro l2 h1 h2 heq
    have ha2 : a ∈ l2 := (heq a).mp (List.mem_cons_self ..)
    rcases List.append_of_mem ha2 with ⟨pre, post, rfl⟩
    rcases nodup_remove_eq h1 h2 heq with ⟨htl, hpp, hiff⟩
    have hrec := ih (pre ++ post) htl hpp hiff
    simp only [List.map_cons, List.map_append, sumNat_append] at hrec ⊢
    change f a + sumNat (tl.map f) = sumNat (pre.map f) + (f a + sumNat (post.map f))
    rw [hrec]
    omega

private theorem xorBool_nodup_eq {α : Type} (f : α → Bool) :
    ∀ (l1 l2 : List α), l1.Nodup → l2.Nodup → (∀ x, x ∈ l1 ↔ x ∈ l2) →
      xorBool (l1.map f) = xorBool (l2.map f) := by
  intro l1
  induction l1 with
  | nil =>
    intro l2 _ _ heq
    cases l2 with
    | nil => rfl
    | cons b bs =>
      have : b ∈ ([] : List α) := (heq b).mpr (List.mem_cons_self ..)
      cases this
  | cons a tl ih =>
    intro l2 h1 h2 heq
    have ha2 : a ∈ l2 := (heq a).mp (List.mem_cons_self ..)
    rcases List.append_of_mem ha2 with ⟨pre, post, rfl⟩
    rcases nodup_remove_eq h1 h2 heq with ⟨htl, hpp, hiff⟩
    have hrec := ih (pre ++ post) htl hpp hiff
    simp only [List.map_cons, List.map_append, xorBool_append] at hrec ⊢
    change xor (f a) (xorBool (tl.map f)) = xor (xorBool (pre.map f)) (xor (f a) (xorBool (post.map f)))
    rw [hrec]
    cases f a <;> cases xorBool (pre.map f) <;> cases xorBool (post.map f) <;> rfl

private theorem nodup_map_of_inj {α β : Type} (f : α → β) (hinj : ∀ a b, f a = f b → a = b) :
    ∀ l : List α, l.Nodup → (l.map f).Nodup := by
  intro l h
  induction l with
  | nil => exact List.nodup_nil
  | cons a tl ih =>
    rw [List.nodup_cons] at h
    rw [List.map_cons, List.nodup_cons]
    refine ⟨?_, ih h.2⟩
    intro hmem
    rcases List.mem_map.mp hmem with ⟨b, hb, hfb⟩
    have : b = a := hinj b a hfb
    exact h.1 (this ▸ hb)

private theorem finRange_map_bijection {n : Nat} (f g : Fin n → Fin n)
    (hfg : ∀ x, f (g x) = x) (hgf : ∀ x, g (f x) = x) :
    ((List.finRange n).map f).Nodup ∧ (∀ x : Fin n, x ∈ List.finRange n ↔ x ∈ (List.finRange n).map f) := by
  have hinj : ∀ a b : Fin n, f a = f b → a = b := fun a b h => by
    have := congrArg g h
    rwa [hgf a, hgf b] at this
  have hnd : ((List.finRange n).map f).Nodup := nodup_map_of_inj f hinj (List.finRange n) (List.nodup_finRange n)
  refine ⟨hnd, fun x => ?_⟩
  constructor
  · intro _
    rw [List.mem_map]
    exact ⟨g x, List.mem_finRange (g x), hfg x⟩
  · intro _
    exact List.mem_finRange x

/-- Hamming weight of a 360-bit vector. -/
def hammingWeight (v : Fin 360 → Bool) : Nat :=
  sumNat ((List.finRange 360).map fun c => if v c then 1 else 0)

/-- Exact GF(2) dot product on Fin 360 and row-space combination on Fin 180. -/
def dot360 (u v : Fin 360 → Bool) : Bool :=
  xorBool ((List.finRange 360).map fun c => u c && v c)

def inKerHX (v : Fin 360 → Bool) : Prop :=
  ∀ r : Fin 180, dot360 (entryHX r) v = false

def inKerHZ (v : Fin 360 → Bool) : Prop :=
  ∀ r : Fin 180, dot360 (entryHZ r) v = false

def rowCombHX (coeff : Fin 180 → Bool) : Fin 360 → Bool :=
  fun c => xorBool ((List.finRange 180).map fun r => coeff r && entryHX r c)

def rowCombHZ (coeff : Fin 180 → Bool) : Fin 360 → Bool :=
  fun c => xorBool ((List.finRange 180).map fun r => coeff r && entryHZ r c)

def inRowSpaceHX (v : Fin 360 → Bool) : Prop :=
  ∃ coeff : Fin 180 → Bool, ∀ c : Fin 360, v c = rowCombHX coeff c

def inRowSpaceHZ (v : Fin 360 → Bool) : Prop :=
  ∃ coeff : Fin 180 → Bool, ∀ c : Fin 360, v c = rowCombHZ coeff c

/-- Nontrivial X-logical (commutes with H_Z, not in row space of H_X) and Z-logical. -/
def isNontrivialXLogical (v : Fin 360 → Bool) : Prop :=
  inKerHZ v ∧ ¬ inRowSpaceHX v

def isNontrivialZLogical (v : Fin 360 → Bool) : Prop :=
  inKerHX v ∧ ¬ inRowSpaceHZ v

/-- Every Z_15 x Z_12 translation preserves Hamming weight identically. -/
theorem hammingWeight_translateVec (dx : Fin 15) (dy : Fin 12) (v : Fin 360 → Bool) :
    hammingWeight (translateVec dx dy v) = hammingWeight v := by
  unfold hammingWeight translateVec
  have hbij := finRange_map_bijection (shift360 dx dy) (shift360 (neg15 dx) (neg12 dy))
    (shift360_inv_right dx dy) (shift360_inv_left dx dy)
  have hmap : ((List.finRange 360).map fun c => if v (shift360 dx dy c) then 1 else 0) =
              (((List.finRange 360).map (shift360 dx dy)).map fun c => if v c then 1 else 0) := by
    rw [List.map_map]; rfl
  rw [hmap]
  exact (sumNat_nodup_eq (fun c => if v c then 1 else 0) (List.finRange 360)
    ((List.finRange 360).map (shift360 dx dy)) (List.nodup_finRange 360) hbij.1 hbij.2).symm

/-- Every Z_15 x Z_12 translation preserves ker(H_X) and ker(H_Z). -/
theorem inKerHX_translateVec (dx : Fin 15) (dy : Fin 12) (v : Fin 360 → Bool) (h : inKerHX v) :
    inKerHX (translateVec dx dy v) := by
  intro r
  unfold dot360 translateVec
  have hbij := finRange_map_bijection (shift360 dx dy) (shift360 (neg15 dx) (neg12 dy))
    (shift360_inv_right dx dy) (shift360_inv_left dx dy)
  have hcongr : ((List.finRange 360).map fun c => entryHX r c && v (shift360 dx dy c)) =
                (((List.finRange 360).map (shift360 dx dy)).map fun c =>
                  entryHX (shift180 dx dy r) c && v c) := by
    rw [List.map_map]
    apply List.map_congr_left
    intro c _
    dsimp only [Function.comp_apply]
    have hs := hx_shift_invariance dx dy (shift180 dx dy r) c
    rw [shift180_inv_left] at hs
    rw [hs]
  rw [hcongr]
  have heq := xorBool_nodup_eq (fun c => entryHX (shift180 dx dy r) c && v c)
    (List.finRange 360) ((List.finRange 360).map (shift360 dx dy))
    (List.nodup_finRange 360) hbij.1 hbij.2
  rw [← heq]
  exact h (shift180 dx dy r)

theorem inKerHZ_translateVec (dx : Fin 15) (dy : Fin 12) (v : Fin 360 → Bool) (h : inKerHZ v) :
    inKerHZ (translateVec dx dy v) := by
  intro r
  unfold dot360 translateVec
  have hbij := finRange_map_bijection (shift360 dx dy) (shift360 (neg15 dx) (neg12 dy))
    (shift360_inv_right dx dy) (shift360_inv_left dx dy)
  have hcongr : ((List.finRange 360).map fun c => entryHZ r c && v (shift360 dx dy c)) =
                (((List.finRange 360).map (shift360 dx dy)).map fun c =>
                  entryHZ (shift180 dx dy r) c && v c) := by
    rw [List.map_map]
    apply List.map_congr_left
    intro c _
    dsimp only [Function.comp_apply]
    have hs := hz_shift_invariance dx dy (shift180 dx dy r) c
    rw [shift180_inv_left] at hs
    rw [hs]
  rw [hcongr]
  have heq := xorBool_nodup_eq (fun c => entryHZ (shift180 dx dy r) c && v c)
    (List.finRange 360) ((List.finRange 360).map (shift360 dx dy))
    (List.nodup_finRange 360) hbij.1 hbij.2
  rw [← heq]
  exact h (shift180 dx dy r)

/-- Every Z_15 x Z_12 translation preserves rowspace(H_X) and rowspace(H_Z) bidirectionally. -/
theorem inRowSpaceHX_translateVec (dx : Fin 15) (dy : Fin 12) (v : Fin 360 → Bool) :
    inRowSpaceHX v → inRowSpaceHX (translateVec dx dy v) := by
  rintro ⟨coeff, hcoeff⟩
  refine ⟨fun r => coeff (shift180 dx dy r), fun c => ?_⟩
  unfold translateVec rowCombHX
  rw [hcoeff (shift360 dx dy c)]
  unfold rowCombHX
  have hbij := finRange_map_bijection (shift180 dx dy) (shift180 (neg15 dx) (neg12 dy))
    (shift180_inv_right dx dy) (shift180_inv_left dx dy)
  have hcongr : ((List.finRange 180).map fun r => coeff (shift180 dx dy r) && entryHX r c) =
                (((List.finRange 180).map (shift180 dx dy)).map fun r =>
                  coeff r && entryHX r (shift360 dx dy c)) := by
    rw [List.map_map]
    apply List.map_congr_left
    intro r _
    dsimp only [Function.comp_apply]
    have hs := hx_shift_invariance dx dy (shift180 dx dy r) c
    rw [shift180_inv_left] at hs
    rw [hs]
  rw [hcongr]
  exact xorBool_nodup_eq (fun r => coeff r && entryHX r (shift360 dx dy c))
    (List.finRange 180) ((List.finRange 180).map (shift180 dx dy))
    (List.nodup_finRange 180) hbij.1 hbij.2

theorem inRowSpaceHZ_translateVec (dx : Fin 15) (dy : Fin 12) (v : Fin 360 → Bool) :
    inRowSpaceHZ v → inRowSpaceHZ (translateVec dx dy v) := by
  rintro ⟨coeff, hcoeff⟩
  refine ⟨fun r => coeff (shift180 dx dy r), fun c => ?_⟩
  unfold translateVec rowCombHZ
  rw [hcoeff (shift360 dx dy c)]
  unfold rowCombHZ
  have hbij := finRange_map_bijection (shift180 dx dy) (shift180 (neg15 dx) (neg12 dy))
    (shift180_inv_right dx dy) (shift180_inv_left dx dy)
  have hcongr : ((List.finRange 180).map fun r => coeff (shift180 dx dy r) && entryHZ r c) =
                (((List.finRange 180).map (shift180 dx dy)).map fun r =>
                  coeff r && entryHZ r (shift360 dx dy c)) := by
    rw [List.map_map]
    apply List.map_congr_left
    intro r _
    dsimp only [Function.comp_apply]
    have hs := hz_shift_invariance dx dy (shift180 dx dy r) c
    rw [shift180_inv_left] at hs
    rw [hs]
  rw [hcongr]
  exact xorBool_nodup_eq (fun r => coeff r && entryHZ r (shift360 dx dy c))
    (List.finRange 180) ((List.finRange 180).map (shift180 dx dy))
    (List.nodup_finRange 180) hbij.1 hbij.2

private theorem translateVec_inv_left (dx : Fin 15) (dy : Fin 12) (v : Fin 360 → Bool) :
    translateVec (neg15 dx) (neg12 dy) (translateVec dx dy v) = v := by
  funext c
  unfold translateVec
  rw [shift360_inv_right]

theorem isNontrivialXLogical_translateVec (dx : Fin 15) (dy : Fin 12) (v : Fin 360 → Bool)
    (h : isNontrivialXLogical v) : isNontrivialXLogical (translateVec dx dy v) := by
  refine ⟨inKerHZ_translateVec dx dy v h.1, fun hrs => h.2 ?_⟩
  have hback := inRowSpaceHX_translateVec (neg15 dx) (neg12 dy) (translateVec dx dy v) hrs
  rwa [translateVec_inv_left] at hback

theorem isNontrivialZLogical_translateVec (dx : Fin 15) (dy : Fin 12) (v : Fin 360 → Bool)
    (h : isNontrivialZLogical v) : isNontrivialZLogical (translateVec dx dy v) := by
  refine ⟨inKerHX_translateVec dx dy v h.1, fun hrs => h.2 ?_⟩
  have hback := inRowSpaceHZ_translateVec (neg15 dx) (neg12 dy) (translateVec dx dy v) hrs
  rwa [translateVec_inv_left] at hback

/-- Universal non-vacuity and zero-vector exclusion for `isAnchored`. -/
theorem isAnchored_implies_anchor_bit (v : Fin 360 → Bool) (h : isAnchored v) :
    v ⟨0, by decide⟩ = true ∨ v ⟨180, by decide⟩ = true := by
  rcases h with hL | ⟨_, hR⟩
  · exact Or.inl hL
  · exact Or.inr hR

theorem not_isAnchored_zero : ¬ isAnchored (fun _ => false) := by
  rintro (h | ⟨_, h⟩) <;> cases h

theorem isAnchored_singleton_L0 : isAnchored (fun c => c == ⟨0, by decide⟩) :=
  Or.inl (by decide)

theorem isAnchored_singleton_R0 : isAnchored (fun c => c == ⟨180, by decide⟩) :=
  Or.inr ⟨fun i => by
    have hlt := i.isLt
    change (⟨i.val, by omega⟩ == (⟨180, by decide⟩ : Fin 360)) = false
    simp [Fin.ext_iff]; omega, by decide⟩

private theorem zero_inRowSpaceHX : inRowSpaceHX (fun _ => false) := by
  refine ⟨fun _ => false, fun c => ?_⟩
  unfold rowCombHX xorBool
  have : ∀ l : List (Fin 180), (l.map fun r => false && entryHX r c).foldr xor false = false := by
    intro l; induction l with
    | nil => rfl
    | cons _ _ ih => simpa using ih
  exact (this (List.finRange 180)).symm

private theorem zero_inRowSpaceHZ : inRowSpaceHZ (fun _ => false) := by
  refine ⟨fun _ => false, fun c => ?_⟩
  unfold rowCombHZ xorBool
  have : ∀ l : List (Fin 180), (l.map fun r => false && entryHZ r c).foldr xor false = false := by
    intro l; induction l with
    | nil => rfl
    | cons _ _ ih => simpa using ih
  exact (this (List.finRange 180)).symm

private theorem exists_true_of_not_inRowSpaceHX (v : Fin 360 → Bool) (h : ¬ inRowSpaceHX v) :
    ∃ c : Fin 360, v c = true := by
  by_cases he : ∃ c : Fin 360, v c = true
  · exact he
  · exfalso
    apply h
    rcases zero_inRowSpaceHX with ⟨coeff, hcoeff⟩
    refine ⟨coeff, fun c => ?_⟩
    cases hv : v c
    · exact hcoeff c
    · exact absurd ⟨c, hv⟩ he

private theorem exists_true_of_not_inRowSpaceHZ (v : Fin 360 → Bool) (h : ¬ inRowSpaceHZ v) :
    ∃ c : Fin 360, v c = true := by
  by_cases he : ∃ c : Fin 360, v c = true
  · exact he
  · exfalso
    apply h
    rcases zero_inRowSpaceHZ with ⟨coeff, hcoeff⟩
    refine ⟨coeff, fun c => ?_⟩
    cases hv : v c
    · exact hcoeff c
    · exact absurd ⟨c, hv⟩ he

/-- Crown-Jewel Exact Reduction Theorems (Seat 1 / M3 Bridge):
    Existence of ANY nontrivial X-logical (or Z-logical) of Hamming weight <= w
    is logically equivalent to existence of an ANCHORED (L0 or R0) nontrivial logical of weight <= w! -/
theorem exists_nontrivX_le_iff_anchored (w : Nat) :
    (∃ v : Fin 360 → Bool, isNontrivialXLogical v ∧ hammingWeight v ≤ w) ↔
    (∃ v : Fin 360 → Bool, isNontrivialXLogical v ∧ hammingWeight v ≤ w ∧ isAnchored v) := by
  constructor
  · rintro ⟨v, hnt, hw⟩
    have hnz := exists_true_of_not_inRowSpaceHX v hnt.2
    rcases anchored_covering v hnz with ⟨dx, dy, hanc⟩
    refine ⟨translateVec dx dy v, isNontrivialXLogical_translateVec dx dy v hnt, ?_, hanc⟩
    rwa [hammingWeight_translateVec]
  · rintro ⟨v, hnt, hw, _⟩
    exact ⟨v, hnt, hw⟩

theorem exists_nontrivZ_le_iff_anchored (w : Nat) :
    (∃ v : Fin 360 → Bool, isNontrivialZLogical v ∧ hammingWeight v ≤ w) ↔
    (∃ v : Fin 360 → Bool, isNontrivialZLogical v ∧ hammingWeight v ≤ w ∧ isAnchored v) := by
  constructor
  · rintro ⟨v, hnt, hw⟩
    have hnz := exists_true_of_not_inRowSpaceHZ v hnt.2
    rcases anchored_covering v hnz with ⟨dx, dy, hanc⟩
    refine ⟨translateVec dx dy v, isNontrivialZLogical_translateVec dx dy v hnt, ?_, hanc⟩
    rwa [hammingWeight_translateVec]
  · rintro ⟨v, hnt, hw, _⟩
    exact ⟨v, hnt, hw⟩

#print axioms hx_shift_invariance
#print axioms hz_shift_invariance
#print axioms hammingWeight_translateVec
#print axioms inKerHX_translateVec
#print axioms inKerHZ_translateVec
#print axioms inRowSpaceHX_translateVec
#print axioms inRowSpaceHZ_translateVec
#print axioms isNontrivialXLogical_translateVec
#print axioms isNontrivialZLogical_translateVec
#print axioms isAnchored_implies_anchor_bit
#print axioms not_isAnchored_zero
#print axioms exists_nontrivX_le_iff_anchored
#print axioms exists_nontrivZ_le_iff_anchored

end QEC360
