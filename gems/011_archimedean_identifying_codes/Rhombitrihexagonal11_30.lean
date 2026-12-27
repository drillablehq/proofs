/-
Pure-Kernel Machine-Checked Proof of Theorem 1 (archimedean_idcodes_v1 / arXiv:2610.32192v4):
  The exact minimum density of an identifying code on the infinite Rhombitrihexagonal
  Archimedean grid (3.4.6.4) is 11/30.

Zero external dependencies (pure Lean 4.34.0 Init core), ZERO `sorry`, ZERO `admit`,
ZERO `native_decide`, ZERO custom axioms (standard kernel axioms only).

Section Map:
  Part I   (Graph Foundation & Cayley Automorphisms): unbounded Z^2 x Fin 6 adjacency,
           exact 4-regularity, edge-reversing involution `revEdge`, symmetry, and rigid
           group action `fromRoot` preserving `nbrAt` index-by-index.
  Part II  (Upper Bound <= 11/30): explicit 30-vertex periodic code `periodicCode` proved
           to satisfy `IsIdentifyingCode periodicCode` over ALL vertices of the infinite grid,
           with exact codeword count 11 per 30-vertex shifted strip.
  Part III (Lower Bound >= 11/30 — Pure Kernel Discharging Bridge): exact Q = 60 integer
           discharging trees `phiHex60` and `phiSq60` (199 nonzero rules), global edge flow
           `dirFlow60` with exact antisymmetry and bound [-28, 28], full bridge from
           `IsIdentifyingCode C` to `validB2` and `globalCharge60 C v >= 22` for ALL `v`.
  Part IV  (Finite-Region Telescoping & Box Density Lower Bound): exact internal-edge
           cancellation over any nodup finite vertex set `S`, yielding
             22 * |S| <= 60 * |S cap C| + 28 * |boundaryHalfEdges S|,
           and on every N x N cell box `boxN N` (6*N^2 vertices, <= 96*N boundary half-edges):
             132 * N^2 <= 60 * |boxN N cap C| + 2688 * N  (density >= 11/30 - 112/(15*N)).
-/

namespace Archimedean3464

-- ===========================================================================
-- PART I: INFINITE GRAPH FOUNDATION & RIGID CAYLEY AUTOMORPHISMS (ZERO TORUS)
-- ===========================================================================

/-- Direction vectors of the triangular Bravais lattice for the 6 hexagon orientations. -/
def dirX : Fin 6 -> Int
  | ⟨0, _⟩ => 1
  | ⟨1, _⟩ => 0
  | ⟨2, _⟩ => -1
  | ⟨3, _⟩ => -1
  | ⟨4, _⟩ => 0
  | ⟨5, _⟩ => 1

def dirY : Fin 6 -> Int
  | ⟨0, _⟩ => 0
  | ⟨1, _⟩ => 1
  | ⟨2, _⟩ => 1
  | ⟨3, _⟩ => 0
  | ⟨4, _⟩ => -1
  | ⟨5, _⟩ => -1

abbrev V3464 := Int × Int × Fin 6

def prevFin6 : Fin 6 -> Fin 6
  | ⟨0, _⟩ => ⟨5, by omega⟩
  | ⟨1, _⟩ => ⟨0, by omega⟩
  | ⟨2, _⟩ => ⟨1, by omega⟩
  | ⟨3, _⟩ => ⟨2, by omega⟩
  | ⟨4, _⟩ => ⟨3, by omega⟩
  | ⟨5, _⟩ => ⟨4, by omega⟩

def nextFin6 : Fin 6 -> Fin 6
  | ⟨0, _⟩ => ⟨1, by omega⟩
  | ⟨1, _⟩ => ⟨2, by omega⟩
  | ⟨2, _⟩ => ⟨3, by omega⟩
  | ⟨3, _⟩ => ⟨4, by omega⟩
  | ⟨4, _⟩ => ⟨5, by omega⟩
  | ⟨5, _⟩ => ⟨0, by omega⟩

def add4Fin6 : Fin 6 -> Fin 6
  | ⟨0, _⟩ => ⟨4, by omega⟩
  | ⟨1, _⟩ => ⟨5, by omega⟩
  | ⟨2, _⟩ => ⟨0, by omega⟩
  | ⟨3, _⟩ => ⟨1, by omega⟩
  | ⟨4, _⟩ => ⟨2, by omega⟩
  | ⟨5, _⟩ => ⟨3, by omega⟩

def add2Fin6 : Fin 6 -> Fin 6
  | ⟨0, _⟩ => ⟨2, by omega⟩
  | ⟨1, _⟩ => ⟨3, by omega⟩
  | ⟨2, _⟩ => ⟨4, by omega⟩
  | ⟨3, _⟩ => ⟨5, by omega⟩
  | ⟨4, _⟩ => ⟨0, by omega⟩
  | ⟨5, _⟩ => ⟨1, by omega⟩

private theorem v3464_eq {i1 i2 j1 j2 : Int} {k1 k2 : Fin 6}
    (hi : i1 = i2) (hj : j1 = j2) (hk : k1 = k2) :
    ((i1, j1, k1) : V3464) = (i2, j2, k2) := by
  subst hi; subst hj; subst hk; rfl

/-- Indexed neighbor function (4 neighbors per vertex on unbounded Z^2 x Fin 6). -/
def nbrAt (v : V3464) (e : Fin 4) : V3464 :=
  let (i, j, k) := v
  let kp := prevFin6 k
  match e with
  | ⟨0, _⟩ => (i, j, nextFin6 k)
  | ⟨1, _⟩ => (i, j, kp)
  | ⟨2, _⟩ => (i + dirX k, j + dirY k, add4Fin6 k)
  | ⟨3, _⟩ => (i + dirX kp, j + dirY kp, add2Fin6 k)

/-- Reversing involution on local edge indices (0 <-> 1 along hexagons, 2 <-> 3 along squares). -/
def revEdge : Fin 4 -> Fin 4
  | ⟨0, _⟩ => ⟨1, by omega⟩
  | ⟨1, _⟩ => ⟨0, by omega⟩
  | ⟨2, _⟩ => ⟨3, by omega⟩
  | ⟨3, _⟩ => ⟨2, by omega⟩

/-- Exact unbounded infinite-grid adjacency list of 3.4.6.4. -/
def nbrs3464 (v : V3464) : List V3464 :=
  [nbrAt v ⟨0, by omega⟩, nbrAt v ⟨1, by omega⟩, nbrAt v ⟨2, by omega⟩, nbrAt v ⟨3, by omega⟩]

/-- Every vertex of 3.4.6.4 has exact degree 4. -/
theorem nbrs3464_len (v : V3464) : (nbrs3464 v).length = 4 := rfl

theorem revEdge_invol (e : Fin 4) : revEdge (revEdge e) = e := by
  rcases e with ⟨e, he⟩
  match e, he with
  | 0, _ | 1, _ | 2, _ | 3, _ => rfl

/-- Traversing edge `e` and then `revEdge e` returns to the exact starting vertex. -/
theorem nbrAt_revEdge (v : V3464) (e : Fin 4) : nbrAt (nbrAt v e) (revEdge e) = v := by
  rcases v with ⟨i, j, ⟨k, hk⟩⟩
  rcases e with ⟨e, he⟩
  match k, hk, e, he with
  | 0, _, 0, _ | 0, _, 1, _ | 0, _, 2, _ | 0, _, 3, _
  | 1, _, 0, _ | 1, _, 1, _ | 1, _, 2, _ | 1, _, 3, _
  | 2, _, 0, _ | 2, _, 1, _ | 2, _, 2, _ | 2, _, 3, _
  | 3, _, 0, _ | 3, _, 1, _ | 3, _, 2, _ | 3, _, 3, _
  | 4, _, 0, _ | 4, _, 1, _ | 4, _, 2, _ | 4, _, 3, _
  | 5, _, 0, _ | 5, _, 1, _ | 5, _, 2, _ | 5, _, 3, _ =>
    simp only [nbrAt, revEdge, nextFin6, prevFin6, add4Fin6, add2Fin6, dirX, dirY]
    try exact v3464_eq (by omega) (by omega) rfl

/-- All 4 neighbors of every vertex are pairwise distinct. -/
theorem nbrAt_inj (v : V3464) (e1 e2 : Fin 4) (h : nbrAt v e1 = nbrAt v e2) : e1 = e2 := by
  rcases v with ⟨i, j, ⟨k, hk⟩⟩
  rcases e1 with ⟨e1, he1⟩
  rcases e2 with ⟨e2, he2⟩
  match k, hk, e1, he1, e2, he2 with
  | 0, _, 0, _, 0, _ | 0, _, 1, _, 1, _ | 0, _, 2, _, 2, _ | 0, _, 3, _, 3, _
  | 1, _, 0, _, 0, _ | 1, _, 1, _, 1, _ | 1, _, 2, _, 2, _ | 1, _, 3, _, 3, _
  | 2, _, 0, _, 0, _ | 2, _, 1, _, 1, _ | 2, _, 2, _, 2, _ | 2, _, 3, _, 3, _
  | 3, _, 0, _, 0, _ | 3, _, 1, _, 1, _ | 3, _, 2, _, 2, _ | 3, _, 3, _, 3, _
  | 4, _, 0, _, 0, _ | 4, _, 1, _, 1, _ | 4, _, 2, _, 2, _ | 4, _, 3, _, 3, _
  | 5, _, 0, _, 0, _ | 5, _, 1, _, 1, _ | 5, _, 2, _, 2, _ | 5, _, 3, _, 3, _ => rfl
  | 0, _, 0, _, 1, _ | 0, _, 0, _, 2, _ | 0, _, 0, _, 3, _
  | 0, _, 1, _, 0, _ | 0, _, 1, _, 2, _ | 0, _, 1, _, 3, _
  | 0, _, 2, _, 0, _ | 0, _, 2, _, 1, _ | 0, _, 2, _, 3, _
  | 0, _, 3, _, 0, _ | 0, _, 3, _, 1, _ | 0, _, 3, _, 2, _
  | 1, _, 0, _, 1, _ | 1, _, 0, _, 2, _ | 1, _, 0, _, 3, _
  | 1, _, 1, _, 0, _ | 1, _, 1, _, 2, _ | 1, _, 1, _, 3, _
  | 1, _, 2, _, 0, _ | 1, _, 2, _, 1, _ | 1, _, 2, _, 3, _
  | 1, _, 3, _, 0, _ | 1, _, 3, _, 1, _ | 1, _, 3, _, 2, _
  | 2, _, 0, _, 1, _ | 2, _, 0, _, 2, _ | 2, _, 0, _, 3, _
  | 2, _, 1, _, 0, _ | 2, _, 1, _, 2, _ | 2, _, 1, _, 3, _
  | 2, _, 2, _, 0, _ | 2, _, 2, _, 1, _ | 2, _, 2, _, 3, _
  | 2, _, 3, _, 0, _ | 2, _, 3, _, 1, _ | 2, _, 3, _, 2, _
  | 3, _, 0, _, 1, _ | 3, _, 0, _, 2, _ | 3, _, 0, _, 3, _
  | 3, _, 1, _, 0, _ | 3, _, 1, _, 2, _ | 3, _, 1, _, 3, _
  | 3, _, 2, _, 0, _ | 3, _, 2, _, 1, _ | 3, _, 2, _, 3, _
  | 3, _, 3, _, 0, _ | 3, _, 3, _, 1, _ | 3, _, 3, _, 2, _
  | 4, _, 0, _, 1, _ | 4, _, 0, _, 2, _ | 4, _, 0, _, 3, _
  | 4, _, 1, _, 0, _ | 4, _, 1, _, 2, _ | 4, _, 1, _, 3, _
  | 4, _, 2, _, 0, _ | 4, _, 2, _, 1, _ | 4, _, 2, _, 3, _
  | 4, _, 3, _, 0, _ | 4, _, 3, _, 1, _ | 4, _, 3, _, 2, _
  | 5, _, 0, _, 1, _ | 5, _, 0, _, 2, _ | 5, _, 0, _, 3, _
  | 5, _, 1, _, 0, _ | 5, _, 1, _, 2, _ | 5, _, 1, _, 3, _
  | 5, _, 2, _, 0, _ | 5, _, 2, _, 1, _ | 5, _, 2, _, 3, _
  | 5, _, 3, _, 0, _ | 5, _, 3, _, 1, _ | 5, _, 3, _, 2, _ =>
    simp [nbrAt, nextFin6, prevFin6, add4Fin6, add2Fin6, dirX, dirY] at h

/-- Undirected symmetry of 3.4.6.4 over ALL infinite coordinates. -/
theorem nbrs3464_symm (u w : V3464) (h : w ∈ nbrs3464 u) : u ∈ nbrs3464 w := by
  simp only [nbrs3464, List.mem_cons, List.not_mem_nil, or_false] at h ⊢
  rcases h with rfl | rfl | rfl | rfl
  · right; left; exact (nbrAt_revEdge u ⟨0, by omega⟩).symm
  · left; exact (nbrAt_revEdge u ⟨1, by omega⟩).symm
  · right; right; right; exact (nbrAt_revEdge u ⟨2, by omega⟩).symm
  · right; right; left; exact (nbrAt_revEdge u ⟨3, by omega⟩).symm

/-- Closed neighborhood N[v] on the infinite grid 3.4.6.4. -/
def closedNbhd (v : V3464) : List V3464 := v :: nbrs3464 v

theorem closedNbhd_symm (u w : V3464) (h : w ∈ closedNbhd u) : u ∈ closedNbhd w := by
  simp only [closedNbhd, List.mem_cons] at h ⊢
  rcases h with rfl | h
  · left; rfl
  · right; exact nbrs3464_symm u w h

/-- 6-fold rotation around the cell hexagon center: powers of `(i, j, k) -> (-j, i+j, k+1)`. -/
def rotN (r : Fin 6) (p : V3464) : V3464 :=
  let (i, j, k) := p
  match r with
  | ⟨0, _⟩ => (i, j, k)
  | ⟨1, _⟩ => (-j, i + j, nextFin6 k)
  | ⟨2, _⟩ => (-i - j, i, add2Fin6 k)
  | ⟨3, _⟩ => (-i, -j, nextFin6 (add2Fin6 k))
  | ⟨4, _⟩ => (j, -i - j, add4Fin6 k)
  | ⟨5, _⟩ => (i + j, -i, prevFin6 k)

/-- Rigid Cayley automorphism mapping `(0, 0, 0)` to `v` (semidirect product action of Z^2 x| C_6). -/
def fromRoot (v p : V3464) : V3464 :=
  let (vi, vj, vk) := v
  let (ri, rj, rk) := rotN vk p
  (ri + vi, rj + vj, rk)

theorem fromRoot_zero (v : V3464) : fromRoot v (0, 0, ⟨0, by omega⟩) = v := by
  rcases v with ⟨vi, vj, ⟨vk, hvk⟩⟩
  match vk, hvk with
  | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ =>
    simp only [fromRoot, rotN, nextFin6, prevFin6, add2Fin6, add4Fin6]
    exact v3464_eq (by omega) (by omega) rfl

private theorem nextFin6_inj {a b : Fin 6} (h : nextFin6 a = nextFin6 b) : a = b := by
  rcases a with ⟨a, ha⟩; rcases b with ⟨b, hb⟩
  match a, ha, b, hb with
  | 0, _, 0, _ | 1, _, 1, _ | 2, _, 2, _ | 3, _, 3, _ | 4, _, 4, _ | 5, _, 5, _ => rfl
  | 0, _, 1, _ | 0, _, 2, _ | 0, _, 3, _ | 0, _, 4, _ | 0, _, 5, _
  | 1, _, 0, _ | 1, _, 2, _ | 1, _, 3, _ | 1, _, 4, _ | 1, _, 5, _
  | 2, _, 0, _ | 2, _, 1, _ | 2, _, 3, _ | 2, _, 4, _ | 2, _, 5, _
  | 3, _, 0, _ | 3, _, 1, _ | 3, _, 2, _ | 3, _, 4, _ | 3, _, 5, _
  | 4, _, 0, _ | 4, _, 1, _ | 4, _, 2, _ | 4, _, 3, _ | 4, _, 5, _
  | 5, _, 0, _ | 5, _, 1, _ | 5, _, 2, _ | 5, _, 3, _ | 5, _, 4, _ => cases h

private theorem add2Fin6_inj {a b : Fin 6} (h : add2Fin6 a = add2Fin6 b) : a = b := by
  rcases a with ⟨a, ha⟩; rcases b with ⟨b, hb⟩
  match a, ha, b, hb with
  | 0, _, 0, _ | 1, _, 1, _ | 2, _, 2, _ | 3, _, 3, _ | 4, _, 4, _ | 5, _, 5, _ => rfl
  | 0, _, 1, _ | 0, _, 2, _ | 0, _, 3, _ | 0, _, 4, _ | 0, _, 5, _
  | 1, _, 0, _ | 1, _, 2, _ | 1, _, 3, _ | 1, _, 4, _ | 1, _, 5, _
  | 2, _, 0, _ | 2, _, 1, _ | 2, _, 3, _ | 2, _, 4, _ | 2, _, 5, _
  | 3, _, 0, _ | 3, _, 1, _ | 3, _, 2, _ | 3, _, 4, _ | 3, _, 5, _
  | 4, _, 0, _ | 4, _, 1, _ | 4, _, 2, _ | 4, _, 3, _ | 4, _, 5, _
  | 5, _, 0, _ | 5, _, 1, _ | 5, _, 2, _ | 5, _, 3, _ | 5, _, 4, _ => cases h

private theorem add4Fin6_inj {a b : Fin 6} (h : add4Fin6 a = add4Fin6 b) : a = b := by
  rcases a with ⟨a, ha⟩; rcases b with ⟨b, hb⟩
  match a, ha, b, hb with
  | 0, _, 0, _ | 1, _, 1, _ | 2, _, 2, _ | 3, _, 3, _ | 4, _, 4, _ | 5, _, 5, _ => rfl
  | 0, _, 1, _ | 0, _, 2, _ | 0, _, 3, _ | 0, _, 4, _ | 0, _, 5, _
  | 1, _, 0, _ | 1, _, 2, _ | 1, _, 3, _ | 1, _, 4, _ | 1, _, 5, _
  | 2, _, 0, _ | 2, _, 1, _ | 2, _, 3, _ | 2, _, 4, _ | 2, _, 5, _
  | 3, _, 0, _ | 3, _, 1, _ | 3, _, 2, _ | 3, _, 4, _ | 3, _, 5, _
  | 4, _, 0, _ | 4, _, 1, _ | 4, _, 2, _ | 4, _, 3, _ | 4, _, 5, _
  | 5, _, 0, _ | 5, _, 1, _ | 5, _, 2, _ | 5, _, 3, _ | 5, _, 4, _ => cases h

private theorem prevFin6_inj {a b : Fin 6} (h : prevFin6 a = prevFin6 b) : a = b := by
  rcases a with ⟨a, ha⟩; rcases b with ⟨b, hb⟩
  match a, ha, b, hb with
  | 0, _, 0, _ | 1, _, 1, _ | 2, _, 2, _ | 3, _, 3, _ | 4, _, 4, _ | 5, _, 5, _ => rfl
  | 0, _, 1, _ | 0, _, 2, _ | 0, _, 3, _ | 0, _, 4, _ | 0, _, 5, _
  | 1, _, 0, _ | 1, _, 2, _ | 1, _, 3, _ | 1, _, 4, _ | 1, _, 5, _
  | 2, _, 0, _ | 2, _, 1, _ | 2, _, 3, _ | 2, _, 4, _ | 2, _, 5, _
  | 3, _, 0, _ | 3, _, 1, _ | 3, _, 2, _ | 3, _, 4, _ | 3, _, 5, _
  | 4, _, 0, _ | 4, _, 1, _ | 4, _, 2, _ | 4, _, 3, _ | 4, _, 5, _
  | 5, _, 0, _ | 5, _, 1, _ | 5, _, 2, _ | 5, _, 3, _ | 5, _, 4, _ => cases h

theorem fromRoot_inj (v p q : V3464) (h : fromRoot v p = fromRoot v q) : p = q := by
  rcases v with ⟨vi, vj, ⟨vk, hvk⟩⟩
  rcases p with ⟨pi, pj, pk⟩
  rcases q with ⟨qi, qj, qk⟩
  match vk, hvk with
  | 0, _ =>
    simp only [fromRoot, rotN, Prod.mk.injEq] at h
    exact v3464_eq (by omega) (by omega) h.2.2
  | 1, _ =>
    simp only [fromRoot, rotN, Prod.mk.injEq] at h
    exact v3464_eq (by omega) (by omega) (nextFin6_inj h.2.2)
  | 2, _ =>
    simp only [fromRoot, rotN, Prod.mk.injEq] at h
    exact v3464_eq (by omega) (by omega) (add2Fin6_inj h.2.2)
  | 3, _ =>
    simp only [fromRoot, rotN, Prod.mk.injEq] at h
    exact v3464_eq (by omega) (by omega) (add2Fin6_inj (nextFin6_inj h.2.2))
  | 4, _ =>
    simp only [fromRoot, rotN, Prod.mk.injEq] at h
    exact v3464_eq (by omega) (by omega) (add4Fin6_inj h.2.2)
  | 5, _ =>
    simp only [fromRoot, rotN, Prod.mk.injEq] at h
    exact v3464_eq (by omega) (by omega) (prevFin6_inj h.2.2)

/-- Group action associativity: `fromRoot (fromRoot v u) p = fromRoot v (fromRoot u p)`. -/
theorem fromRoot_comp (v u p : V3464) : fromRoot (fromRoot v u) p = fromRoot v (fromRoot u p) := by
  rcases v with ⟨vi, vj, ⟨vk, hvk⟩⟩
  rcases u with ⟨ui, uj, ⟨uk, huk⟩⟩
  rcases p with ⟨pi, pj, ⟨pk, hpk⟩⟩
  match vk, hvk, uk, huk with
  | 0, _, 0, _ | 0, _, 1, _ | 0, _, 2, _ | 0, _, 3, _ | 0, _, 4, _ | 0, _, 5, _
  | 1, _, 0, _ | 1, _, 1, _ | 1, _, 2, _ | 1, _, 3, _ | 1, _, 4, _ | 1, _, 5, _
  | 2, _, 0, _ | 2, _, 1, _ | 2, _, 2, _ | 2, _, 3, _ | 2, _, 4, _ | 2, _, 5, _
  | 3, _, 0, _ | 3, _, 1, _ | 3, _, 2, _ | 3, _, 3, _ | 3, _, 4, _ | 3, _, 5, _
  | 4, _, 0, _ | 4, _, 1, _ | 4, _, 2, _ | 4, _, 3, _ | 4, _, 4, _ | 4, _, 5, _
  | 5, _, 0, _ | 5, _, 1, _ | 5, _, 2, _ | 5, _, 3, _ | 5, _, 4, _ | 5, _, 5, _ =>
    simp only [fromRoot, rotN, nextFin6, prevFin6, add2Fin6, add4Fin6]
    apply v3464_eq (by omega) (by omega)
    match pk, hpk with
    | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ => rfl

/-- `fromRoot v` preserves every neighbor index `e : Fin 4` identically! -/
theorem fromRoot_nbrAt (v u : V3464) (e : Fin 4) :
    fromRoot v (nbrAt u e) = nbrAt (fromRoot v u) e := by
  rcases v with ⟨vi, vj, ⟨vk, hvk⟩⟩
  rcases u with ⟨ui, uj, ⟨uk, huk⟩⟩
  rcases e with ⟨e, he⟩
  match vk, hvk, uk, huk, e, he with
  | 0, _, 0, _, 0, _ | 0, _, 0, _, 1, _ | 0, _, 0, _, 2, _ | 0, _, 0, _, 3, _
  | 0, _, 1, _, 0, _ | 0, _, 1, _, 1, _ | 0, _, 1, _, 2, _ | 0, _, 1, _, 3, _
  | 0, _, 2, _, 0, _ | 0, _, 2, _, 1, _ | 0, _, 2, _, 2, _ | 0, _, 2, _, 3, _
  | 0, _, 3, _, 0, _ | 0, _, 3, _, 1, _ | 0, _, 3, _, 2, _ | 0, _, 3, _, 3, _
  | 0, _, 4, _, 0, _ | 0, _, 4, _, 1, _ | 0, _, 4, _, 2, _ | 0, _, 4, _, 3, _
  | 0, _, 5, _, 0, _ | 0, _, 5, _, 1, _ | 0, _, 5, _, 2, _ | 0, _, 5, _, 3, _
  | 1, _, 0, _, 0, _ | 1, _, 0, _, 1, _ | 1, _, 0, _, 2, _ | 1, _, 0, _, 3, _
  | 1, _, 1, _, 0, _ | 1, _, 1, _, 1, _ | 1, _, 1, _, 2, _ | 1, _, 1, _, 3, _
  | 1, _, 2, _, 0, _ | 1, _, 2, _, 1, _ | 1, _, 2, _, 2, _ | 1, _, 2, _, 3, _
  | 1, _, 3, _, 0, _ | 1, _, 3, _, 1, _ | 1, _, 3, _, 2, _ | 1, _, 3, _, 3, _
  | 1, _, 4, _, 0, _ | 1, _, 4, _, 1, _ | 1, _, 4, _, 2, _ | 1, _, 4, _, 3, _
  | 1, _, 5, _, 0, _ | 1, _, 5, _, 1, _ | 1, _, 5, _, 2, _ | 1, _, 5, _, 3, _
  | 2, _, 0, _, 0, _ | 2, _, 0, _, 1, _ | 2, _, 0, _, 2, _ | 2, _, 0, _, 3, _
  | 2, _, 1, _, 0, _ | 2, _, 1, _, 1, _ | 2, _, 1, _, 2, _ | 2, _, 1, _, 3, _
  | 2, _, 2, _, 0, _ | 2, _, 2, _, 1, _ | 2, _, 2, _, 2, _ | 2, _, 2, _, 3, _
  | 2, _, 3, _, 0, _ | 2, _, 3, _, 1, _ | 2, _, 3, _, 2, _ | 2, _, 3, _, 3, _
  | 2, _, 4, _, 0, _ | 2, _, 4, _, 1, _ | 2, _, 4, _, 2, _ | 2, _, 4, _, 3, _
  | 2, _, 5, _, 0, _ | 2, _, 5, _, 1, _ | 2, _, 5, _, 2, _ | 2, _, 5, _, 3, _
  | 3, _, 0, _, 0, _ | 3, _, 0, _, 1, _ | 3, _, 0, _, 2, _ | 3, _, 0, _, 3, _
  | 3, _, 1, _, 0, _ | 3, _, 1, _, 1, _ | 3, _, 1, _, 2, _ | 3, _, 1, _, 3, _
  | 3, _, 2, _, 0, _ | 3, _, 2, _, 1, _ | 3, _, 2, _, 2, _ | 3, _, 2, _, 3, _
  | 3, _, 3, _, 0, _ | 3, _, 3, _, 1, _ | 3, _, 3, _, 2, _ | 3, _, 3, _, 3, _
  | 3, _, 4, _, 0, _ | 3, _, 4, _, 1, _ | 3, _, 4, _, 2, _ | 3, _, 4, _, 3, _
  | 3, _, 5, _, 0, _ | 3, _, 5, _, 1, _ | 3, _, 5, _, 2, _ | 3, _, 5, _, 3, _
  | 4, _, 0, _, 0, _ | 4, _, 0, _, 1, _ | 4, _, 0, _, 2, _ | 4, _, 0, _, 3, _
  | 4, _, 1, _, 0, _ | 4, _, 1, _, 1, _ | 4, _, 1, _, 2, _ | 4, _, 1, _, 3, _
  | 4, _, 2, _, 0, _ | 4, _, 2, _, 1, _ | 4, _, 2, _, 2, _ | 4, _, 2, _, 3, _
  | 4, _, 3, _, 0, _ | 4, _, 3, _, 1, _ | 4, _, 3, _, 2, _ | 4, _, 3, _, 3, _
  | 4, _, 4, _, 0, _ | 4, _, 4, _, 1, _ | 4, _, 4, _, 2, _ | 4, _, 4, _, 3, _
  | 4, _, 5, _, 0, _ | 4, _, 5, _, 1, _ | 4, _, 5, _, 2, _ | 4, _, 5, _, 3, _
  | 5, _, 0, _, 0, _ | 5, _, 0, _, 1, _ | 5, _, 0, _, 2, _ | 5, _, 0, _, 3, _
  | 5, _, 1, _, 0, _ | 5, _, 1, _, 1, _ | 5, _, 1, _, 2, _ | 5, _, 1, _, 3, _
  | 5, _, 2, _, 0, _ | 5, _, 2, _, 1, _ | 5, _, 2, _, 2, _ | 5, _, 2, _, 3, _
  | 5, _, 3, _, 0, _ | 5, _, 3, _, 1, _ | 5, _, 3, _, 2, _ | 5, _, 3, _, 3, _
  | 5, _, 4, _, 0, _ | 5, _, 4, _, 1, _ | 5, _, 4, _, 2, _ | 5, _, 4, _, 3, _
  | 5, _, 5, _, 0, _ | 5, _, 5, _, 1, _ | 5, _, 5, _, 2, _ | 5, _, 5, _, 3, _ =>
    simp only [fromRoot, rotN, nbrAt, nextFin6, prevFin6, add4Fin6, add2Fin6, dirX, dirY]
    try exact v3464_eq (by omega) (by omega) rfl

theorem closedNbhd_fromRoot (v u : V3464) :
    (closedNbhd u).map (fromRoot v) = closedNbhd (fromRoot v u) := by
  simp only [closedNbhd, nbrs3464, List.map_cons, List.map_nil, fromRoot_nbrAt]

-- ===========================================================================
-- PART II: IDENTIFYING CODES & UPPER BOUND (<= 11/30 ON ENTIRE INFINITE GRID)
-- ===========================================================================

/-- Textbook definition of an identifying code on the infinite grid 3.4.6.4:
    every vertex is dominated and distinct vertices have distinct identifying sets N[u] cap C. -/
def IsIdentifyingCode (C : V3464 -> Bool) : Prop :=
  (∀ u : V3464, ∃ w : V3464, w ∈ closedNbhd u ∧ C w = true) ∧
  (∀ u w : V3464, (∀ z : V3464, (z ∈ closedNbhd u ∧ C z = true) ↔ (z ∈ closedNbhd w ∧ C z = true)) → u = w)

/-- Periodic codeword membership for Hermite normal form [[5, 1], [0, 1]] (30 vertices, 11 codewords). -/
def periodicCode (v : V3464) : Bool :=
  let (i, j, k) := v
  let q : Int := (i - j) % 5
  let qn : Nat := if q < 0 then (q + 5).toNat else q.toNat
  let idx : Nat := 6 * qn + k.val
  idx == 0 || idx == 1 || idx == 2 || idx == 6 || idx == 7 || idx == 8 ||
  idx == 12 || idx == 13 || idx == 19 || idx == 25 || idx == 26

/-- Fundamental domain vertices (q, 0, k) for q in 0..4, k in 0..5 (30 vertices total). -/
def fd30 : List V3464 :=
  (List.range 5).flatMap fun (q : Nat) =>
    (List.range 6).filterMap fun (k : Nat) =>
      if hk : k < 6 then some (Int.ofNat q, (0 : Int), ⟨k, hk⟩) else none

def shiftV (di dj : Int) (v : V3464) : V3464 :=
  let (i, j, k) := v
  (i + di, j + dj, k)

theorem shiftV_inj (di dj : Int) (u w : V3464) (h : shiftV di dj u = shiftV di dj w) : u = w := by
  rcases u with ⟨ui, uj, uk⟩
  rcases w with ⟨wi, wj, wk⟩
  simp only [shiftV, Prod.mk.injEq] at h
  exact v3464_eq (by omega) (by omega) h.2.2

theorem shiftV_add (d1i d1j d2i d2j : Int) (v : V3464) :
    shiftV d1i d1j (shiftV d2i d2j v) = shiftV (d1i + d2i) (d1j + d2j) v := by
  rcases v with ⟨i, j, k⟩
  simp only [shiftV]
  exact v3464_eq (by omega) (by omega) rfl

theorem periodicCode_shift_invariant (i j a b : Int) (k : Fin 6) :
    periodicCode (i + (5 * a + b), j + b, k) = periodicCode (i, j, k) := by
  simp only [periodicCode]
  have hmod : (i + (5 * a + b) - (j + b)) % 5 = (i - j) % 5 := by omega
  rw [hmod]

theorem periodicCode_sublattice_shift (a b : Int) (v : V3464) :
    periodicCode (shiftV (5 * a + b) b v) = periodicCode v := by
  rcases v with ⟨i, j, k⟩
  exact periodicCode_shift_invariant i j a b k

theorem exists_fd_rep (v : V3464) :
    ∃ u : V3464, u ∈ fd30 ∧ ∃ (a b : Int), v = shiftV (5 * a + b) b u := by
  rcases v with ⟨i, j, ⟨k, hk⟩⟩
  have hr0 : 0 ≤ (i - j) % 5 := Int.emod_nonneg (i - j) (by decide)
  have hr5 : (i - j) % 5 < 5 := Int.emod_lt_of_pos (i - j) (by decide)
  let q : Nat := ((i - j) % 5).toNat
  have hq5 : q < 5 := by omega
  have hr_eq : Int.ofNat q = (i - j) % 5 := Int.toNat_of_nonneg hr0
  refine ⟨(Int.ofNat q, 0, ⟨k, hk⟩), ?_, (i - j) / 5, j, ?_⟩
  · have hmem : ∀ (q' k' : Nat) (hq' : q' < 5) (hk' : k' < 6), (Int.ofNat q', (0 : Int), ⟨k', hk'⟩) ∈ fd30 := by
      intro q' k' hq' hk'
      match q', hq', k', hk' with
      | 0, _, 0, _ | 0, _, 1, _ | 0, _, 2, _ | 0, _, 3, _ | 0, _, 4, _ | 0, _, 5, _
      | 1, _, 0, _ | 1, _, 1, _ | 1, _, 2, _ | 1, _, 3, _ | 1, _, 4, _ | 1, _, 5, _
      | 2, _, 0, _ | 2, _, 1, _ | 2, _, 2, _ | 2, _, 3, _ | 2, _, 4, _ | 2, _, 5, _
      | 3, _, 0, _ | 3, _, 1, _ | 3, _, 2, _ | 3, _, 3, _ | 3, _, 4, _ | 3, _, 5, _
      | 4, _, 0, _ | 4, _, 1, _ | 4, _, 2, _ | 4, _, 3, _ | 4, _, 4, _ | 4, _, 5, _ => decide +revert
    exact hmem q k hq5 hk
  · simp only [shiftV]
    exact v3464_eq (by omega) (by omega) rfl

theorem nbrAt_shift (di dj : Int) (v : V3464) (e : Fin 4) :
    nbrAt (shiftV di dj v) e = shiftV di dj (nbrAt v e) := by
  rcases v with ⟨i, j, k⟩
  rcases e with ⟨e, he⟩
  match e, he with
  | 0, _ | 1, _ => rfl
  | 2, _ | 3, _ =>
    simp only [nbrAt, shiftV]
    exact v3464_eq (by omega) (by omega) rfl

theorem closedNbhd_shift (di dj : Int) (v : V3464) :
    closedNbhd (shiftV di dj v) = (closedNbhd v).map (shiftV di dj) := by
  simp only [closedNbhd, nbrs3464, List.map_cons, List.map_nil, nbrAt_shift]

theorem fd30_len : fd30.length = 30 := by decide
theorem periodicCode_count : (fd30.filter periodicCode).length = 11 := by decide

def idSet (v : V3464) : List V3464 := (closedNbhd v).filter periodicCode

def sameCoordSet (a b : List V3464) : Bool :=
  a.all (fun x => b.contains x) && b.all (fun x => a.contains x)

def distLe2Neq (u : V3464) : List V3464 :=
  let d1 := nbrs3464 u
  let d2 := d1.flatMap nbrs3464
  (d1 ++ d2).filter (fun w => w != u)

def checkVertexIdentifying (u : V3464) : Bool :=
  let iu := idSet u
  (!iu.isEmpty) && (distLe2Neq u).all (fun w => !sameCoordSet iu (idSet w))

/-- All 30 fundamental-domain vertices satisfy domination & infinite-grid separation (pure kernel decide). -/
theorem periodicCode_identifying_fd : fd30.all checkVertexIdentifying = true := by decide

/-- If two distinct vertices share a closed-neighborhood vertex, the second lies in `distLe2Neq` of the first. -/
theorem mem_distLe2Neq_of_common_closedNbhd (u w z : V3464) (hne : u ≠ w)
    (hzu : z ∈ closedNbhd u) (hzw : z ∈ closedNbhd w) : w ∈ distLe2Neq u := by
  have hwz : w ∈ closedNbhd z := closedNbhd_symm w z hzw
  simp only [closedNbhd, List.mem_cons] at hzu hwz
  simp only [distLe2Neq, List.mem_filter, List.mem_append, List.mem_flatMap, bne_iff_ne]
  refine ⟨?_, Ne.symm hne⟩
  rcases hzu with rfl | hzu'
  · rcases hwz with rfl | hwz'
    · exact False.elim (hne rfl)
    · left; exact hwz'
  · rcases hwz with rfl | hwz'
    · left; exact hzu'
    · right; exact ⟨z, hzu', hwz'⟩

/-- Main Upper-Bound Theorem: `periodicCode` is a valid identifying code on the ENTIRE infinite grid 3.4.6.4! -/
theorem periodicCode_isIdentifyingCode : IsIdentifyingCode periodicCode := by
  constructor
  · intro u
    rcases exists_fd_rep u with ⟨u0, hu0, a, b, rfl⟩
    have hchk : checkVertexIdentifying u0 = true := (List.all_eq_true.mp periodicCode_identifying_fd) u0 hu0
    simp only [checkVertexIdentifying, Bool.and_eq_true, Bool.not_eq_true'] at hchk
    have hne : (idSet u0).isEmpty = false := hchk.1
    cases hid : idSet u0 with
    | nil => rw [hid] at hne; cases hne
    | cons z0 rest =>
      have hz0 : z0 ∈ idSet u0 := by rw [hid]; exact List.mem_cons_self
      simp only [idSet, List.mem_filter] at hz0
      refine ⟨shiftV (5 * a + b) b z0, ?_, ?_⟩
      · rw [closedNbhd_shift]; exact List.mem_map_of_mem hz0.1
      · rw [periodicCode_sublattice_shift]; exact hz0.2
  · intro u w hsame
    apply Classical.byContradiction
    intro hne
    rcases exists_fd_rep u with ⟨u0, hu0, a, b, rfl⟩
    have hchk : checkVertexIdentifying u0 = true := (List.all_eq_true.mp periodicCode_identifying_fd) u0 hu0
    simp only [checkVertexIdentifying, Bool.and_eq_true, Bool.not_eq_true'] at hchk
    have hne_id : (idSet u0).isEmpty = false := hchk.1
    cases hid : idSet u0 with
    | nil => rw [hid] at hne_id; cases hne_id
    | cons z0 rest =>
      have hz0 : z0 ∈ idSet u0 := by rw [hid]; exact List.mem_cons_self
      simp only [idSet, List.mem_filter] at hz0
      let di : Int := 5 * a + b
      let dj : Int := b
      have hz_u : shiftV di dj z0 ∈ closedNbhd (shiftV di dj u0) ∧ periodicCode (shiftV di dj z0) = true := by
        refine ⟨?_, ?_⟩
        · rw [closedNbhd_shift]; exact List.mem_map_of_mem hz0.1
        · rw [periodicCode_sublattice_shift]; exact hz0.2
      have hz_w : shiftV di dj z0 ∈ closedNbhd w ∧ periodicCode (shiftV di dj z0) = true := (hsame _).mp hz_u
      let w0 : V3464 := shiftV (-di) (-dj) w
      have hw_eq : w = shiftV di dj w0 := by
        simp only [w0, shiftV_add]
        rcases w with ⟨wi, wj, wk⟩
        simp only [shiftV]
        exact v3464_eq (by omega) (by omega) rfl
      have hne0 : u0 ≠ w0 := fun heq => hne (by rw [hw_eq, heq])
      have hz0_w0 : z0 ∈ closedNbhd w0 := by
        have hm : shiftV di dj z0 ∈ (closedNbhd w0).map (shiftV di dj) := by
          rw [← closedNbhd_shift, ← hw_eq]; exact hz_w.1
        rcases List.mem_map.mp hm with ⟨y, hy, hyeq⟩
        have := shiftV_inj di dj y z0 hyeq
        subst this; exact hy
      have hw0_in : w0 ∈ distLe2Neq u0 := mem_distLe2Neq_of_common_closedNbhd u0 w0 z0 hne0 hz0.1 hz0_w0
      have hnot_same : sameCoordSet (idSet u0) (idSet w0) = false := by
        have hall := (List.all_eq_true.mp hchk.2) w0 hw0_in
        simpa [Bool.not_eq_true'] using hall
      have hsame0 : ∀ y : V3464, (y ∈ idSet u0) ↔ (y ∈ idSet w0) := by
        intro y
        simp only [idSet, List.mem_filter]
        constructor
        · rintro ⟨hy, hCy⟩
          have hy' : shiftV di dj y ∈ closedNbhd (shiftV di dj u0) ∧ periodicCode (shiftV di dj y) = true :=
            ⟨by rw [closedNbhd_shift]; exact List.mem_map_of_mem hy, by rw [periodicCode_sublattice_shift]; exact hCy⟩
          have hw' := (hsame _).mp hy'
          rw [hw_eq, closedNbhd_shift] at hw'
          rcases List.mem_map.mp hw'.1 with ⟨y', hy'', hyeq⟩
          have := shiftV_inj di dj y' y hyeq
          subst this; exact ⟨hy'', hCy⟩
        · rintro ⟨hy, hCy⟩
          have hy' : shiftV di dj y ∈ closedNbhd w ∧ periodicCode (shiftV di dj y) = true :=
            ⟨by rw [hw_eq, closedNbhd_shift]; exact List.mem_map_of_mem hy, by rw [periodicCode_sublattice_shift]; exact hCy⟩
          have hu' := (hsame _).mpr hy'
          rw [closedNbhd_shift] at hu'
          rcases List.mem_map.mp hu'.1 with ⟨y', hy'', hyeq⟩
          have := shiftV_inj di dj y' y hyeq
          subst this; exact ⟨hy'', hCy⟩
      have htrue : sameCoordSet (idSet u0) (idSet w0) = true := by
        simp only [sameCoordSet, Bool.and_eq_true, List.all_eq_true, List.contains_eq_mem, decide_eq_true_eq]
        exact ⟨fun y hy => (hsame0 y).mp hy, fun y hy => (hsame0 y).mpr hy⟩
      rw [htrue] at hnot_same
      cases hnot_same

/-- Exact codeword count of `periodicCode` on any shifted 5-cell horizontal strip (30 vertices -> 11 codewords). -/
def strip30 (i0 j0 : Int) : List V3464 :=
  fd30.map (shiftV i0 j0)

theorem strip30_len (i0 j0 : Int) : (strip30 i0 j0).length = 30 := by
  simp [strip30, fd30_len]

private theorem periodicCode_mod_eq (i1 j1 i2 j2 : Int) (k : Fin 6)
    (h : (i1 - j1) % 5 = (i2 - j2) % 5) :
    periodicCode (i1, j1, k) = periodicCode (i2, j2, k) := by
  simp only [periodicCode]
  rw [h]

theorem periodicCode_strip30_count (i0 j0 : Int) :
    ((strip30 i0 j0).filter periodicCode).length = 11 := by
  have hmod : ∀ (r : Nat) (hr : r < 5),
      ((fd30.map (fun v => (v.1 + Int.ofNat r, v.2.1, v.2.2))).filter periodicCode).length = 11 := by
    intro r hr
    match r, hr with
    | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ => decide +revert
  have hr0 : 0 ≤ (i0 - j0) % 5 := Int.emod_nonneg (i0 - j0) (by decide)
  have hr5 : (i0 - j0) % 5 < 5 := Int.emod_lt_of_pos (i0 - j0) (by decide)
  let r : Nat := ((i0 - j0) % 5).toNat
  have hr_lt : r < 5 := by omega
  have hr_eq : Int.ofNat r = (i0 - j0) % 5 := Int.toNat_of_nonneg hr0
  have heq : (strip30 i0 j0).filter periodicCode =
      ((fd30.map (fun v => (v.1 + Int.ofNat r, v.2.1, v.2.2))).filter periodicCode).map
        (fun v => (v.1 + (i0 - Int.ofNat r), v.2.1 + j0, v.2.2)) := by
    simp only [strip30, List.filter_map, List.map_map]
    congr 1
    · funext v
      rcases v with ⟨vi, vj, vk⟩
      simp only [Function.comp_apply, shiftV]
      exact v3464_eq (by omega) (by omega) rfl
    · congr 1
      funext v
      rcases v with ⟨vi, vj, vk⟩
      simp only [Function.comp_apply, shiftV]
      exact periodicCode_mod_eq (vi + i0) (vj + j0) (vi + Int.ofNat r) vj vk (by omega)
  rw [heq, List.length_map]
  exact hmod r hr_lt

-- ===========================================================================
-- PART III: PURE-KERNEL Q = 60 DISCHARGING BRIDGE & LOWER BOUND (>= 11/30)
-- ===========================================================================

/-- Explicit 13 vertices of B_2((0, 0, 0)). -/
def b0V0 : V3464 := (0, 0, ⟨0, by omega⟩)
def b1V0 : V3464 := (0, 0, ⟨1, by omega⟩)
def b2V0 : V3464 := (0, 0, ⟨5, by omega⟩)
def b3V0 : V3464 := (1, 0, ⟨4, by omega⟩)
def b4V0 : V3464 := (1, -1, ⟨2, by omega⟩)
def b5V0 : V3464 := (0, 0, ⟨2, by omega⟩)
def b6V0 : V3464 := (0, 1, ⟨5, by omega⟩)
def b7V0 : V3464 := (1, 0, ⟨3, by omega⟩)
def b8V0 : V3464 := (0, 0, ⟨4, by omega⟩)
def b9V0 : V3464 := (1, -1, ⟨3, by omega⟩)
def b10V0 : V3464 := (0, -1, ⟨1, by omega⟩)
def b11V0 : V3464 := (1, 0, ⟨5, by omega⟩)
def b12V0 : V3464 := (1, -1, ⟨1, by omega⟩)

private theorem closedNbhd_b0V0 : closedNbhd b0V0 = [b0V0, b1V0, b2V0, b3V0, b4V0] := by decide
private theorem closedNbhd_b1V0 : closedNbhd b1V0 = [b1V0, b5V0, b0V0, b6V0, b7V0] := by decide
private theorem closedNbhd_b2V0 : closedNbhd b2V0 = [b2V0, b0V0, b8V0, b9V0, b10V0] := by decide
private theorem closedNbhd_b3V0 : closedNbhd b3V0 = [b3V0, b11V0, b7V0, b4V0, b0V0] := by decide
private theorem closedNbhd_b4V0 : closedNbhd b4V0 = [b4V0, b9V0, b12V0, b0V0, b3V0] := by decide

private theorem fr_b1_b0 : fromRoot b1V0 b0V0 = b1V0 := by decide
private theorem fr_b1_b2 : fromRoot b1V0 b2V0 = b0V0 := by decide
private theorem fr_b1_b1 : fromRoot b1V0 b1V0 = b5V0 := by decide
private theorem fr_b1_b3 : fromRoot b1V0 b3V0 = b6V0 := by decide
private theorem fr_b1_b4 : fromRoot b1V0 b4V0 = b7V0 := by decide
private theorem fr_b1_b8 : fromRoot b1V0 b8V0 = b2V0 := by decide
private theorem fr_b1_b10 : fromRoot b1V0 b10V0 = b4V0 := by decide
private theorem fr_b1_b9 : fromRoot b1V0 b9V0 = b3V0 := by decide
private theorem fr_b2_b0 : fromRoot b2V0 b0V0 = b2V0 := by decide
private theorem fr_b2_b1 : fromRoot b2V0 b1V0 = b0V0 := by decide
private theorem fr_b2_b2 : fromRoot b2V0 b2V0 = b8V0 := by decide
private theorem fr_b2_b4 : fromRoot b2V0 b4V0 = b10V0 := by decide
private theorem fr_b2_b3 : fromRoot b2V0 b3V0 = b9V0 := by decide
private theorem fr_b2_b5 : fromRoot b2V0 b5V0 = b1V0 := by decide
private theorem fr_b2_b6 : fromRoot b2V0 b6V0 = b3V0 := by decide
private theorem fr_b2_b7 : fromRoot b2V0 b7V0 = b4V0 := by decide
private theorem fr_b3_b0 : fromRoot b3V0 b0V0 = b3V0 := by decide
private theorem fr_b3_b4 : fromRoot b3V0 b4V0 = b0V0 := by decide
private theorem fr_b3_b3 : fromRoot b3V0 b3V0 = b4V0 := by decide
private theorem fr_b3_b1 : fromRoot b3V0 b1V0 = b11V0 := by decide
private theorem fr_b3_b2 : fromRoot b3V0 b2V0 = b7V0 := by decide
private theorem fr_b3_b12 : fromRoot b3V0 b12V0 = b2V0 := by decide
private theorem fr_b3_b9 : fromRoot b3V0 b9V0 = b1V0 := by decide
private theorem fr_b3_b7 : fromRoot b3V0 b7V0 = b12V0 := by decide
private theorem fr_b3_b11 : fromRoot b3V0 b11V0 = b9V0 := by decide
private theorem fr_b3_b10 : fromRoot b3V0 b10V0 = b6V0 := by decide
private theorem fr_b4_b0 : fromRoot b4V0 b0V0 = b4V0 := by decide
private theorem fr_b4_b3 : fromRoot b4V0 b3V0 = b0V0 := by decide
private theorem fr_b4_b4 : fromRoot b4V0 b4V0 = b3V0 := by decide
private theorem fr_b4_b2 : fromRoot b4V0 b2V0 = b12V0 := by decide
private theorem fr_b4_b1 : fromRoot b4V0 b1V0 = b9V0 := by decide
private theorem fr_b4_b11 : fromRoot b4V0 b11V0 = b1V0 := by decide
private theorem fr_b4_b7 : fromRoot b4V0 b7V0 = b2V0 := by decide
private theorem fr_b4_b9 : fromRoot b4V0 b9V0 = b11V0 := by decide
private theorem fr_b4_b12 : fromRoot b4V0 b12V0 = b7V0 := by decide
private theorem fr_b4_b6 : fromRoot b4V0 b6V0 = b10V0 := by decide

/-- Exact balanced binary decision tree for hexagon-edge potential `phiHex60` (Q = 60, 8 overlap bits). -/
def phiHex60 (x0 x1 x2 x3 x4 x5 x6 x7 : Bool) : Int :=
  (if x0 then (if x1 then (if x2 then 0 else (if x3 then 0 else (if x4 then 0 else (if x5 then (if x7 then -2 else -6) else (if x6 then (if x7 then -2 else -6) else (if x7 then -2 else 0)))))) else 0) else (if x1 then (if x2 then (if x3 then (if x4 then -11 else -18) else (if x4 then (if x6 then -4 else (if x7 then -4 else -7)) else (if x6 then -12 else (if x7 then -12 else -13)))) else (if x3 then (if x4 then (if x6 then (if x7 then -19 else -22) else -16) else (if x7 then -21 else -18)) else (if x4 then -22 else (if x5 then (if x6 then (if x7 then -21 else -24) else (if x7 then -21 else -25)) else (if x6 then (if x7 then -21 else -24) else (if x7 then -21 else 0)))))) else (if x2 then (if x3 then 0 else (if x4 then 0 else (if x5 then (if x6 then 0 else (if x7 then 1 else 0)) else 0))) else (if x3 then 0 else (if x4 then (if x5 then (if x6 then 0 else (if x7 then 0 else -1)) else 0) else 0)))))

/-- Exact balanced binary decision tree for square-edge potential `phiSq60` (Q = 60, 10 overlap bits). -/
def phiSq60 (x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 : Bool) : Int :=
  (if x0 then (if x1 then (if x2 then (if x3 then 0 else (if x4 then 0 else (if x5 then (if x6 then (if x7 then (if x9 then 0 else -3) else (if x8 then (if x9 then -2 else -5) else 0)) else (if x7 then (if x8 then 0 else -2) else (if x8 then (if x9 then -4 else 0) else 0))) else (if x6 then (if x7 then (if x9 then 0 else -3) else (if x8 then (if x9 then 0 else -3) else 0)) else 0)))) else (if x3 then 0 else (if x4 then 0 else (if x5 then (if x6 then (if x7 then (if x9 then 0 else -6) else (if x8 then (if x9 then -2 else -8) else 0)) else (if x7 then -5 else (if x8 then (if x9 then -7 else -1) else 0))) else (if x6 then (if x7 then (if x9 then 0 else -6) else (if x8 then (if x9 then -2 else -8) else 0)) else 0))))) else 0) else (if x1 then (if x2 then (if x3 then (if x4 then 0 else (if x5 then (if x6 then (if x7 then -3 else (if x8 then 0 else -6)) else (if x7 then (if x8 then 0 else -3) else (if x8 then 0 else -6))) else (if x6 then (if x7 then -3 else (if x8 then 0 else -6)) else 0))) else (if x4 then (if x5 then (if x6 then (if x7 then (if x9 then 0 else -3) else (if x9 then -3 else -6)) else (if x9 then 0 else -6)) else (if x6 then (if x7 then (if x9 then 0 else -3) else (if x8 then (if x9 then 0 else -3) else (if x9 then -3 else -6))) else 0)) else (if x5 then (if x6 then (if x7 then (if x8 then -11 else -22) else (if x8 then -22 else 0)) else (if x7 then (if x8 then 0 else -12) else (if x8 then -11 else 0))) else (if x6 then (if x7 then (if x8 then 0 else -11) else (if x8 then -10 else 0)) else 0)))) else (if x3 then (if x4 then (if x5 then 0 else (if x6 then 0 else (if x7 then (if x9 then 0 else 3) else 0))) else (if x5 then (if x6 then (if x7 then -1 else -4) else (if x7 then (if x9 then -1 else 0) else (if x9 then -4 else -3))) else (if x6 then (if x7 then -1 else -4) else (if x7 then (if x9 then -1 else 0) else (if x8 then (if x9 then -4 else -3) else 0))))) else (if x4 then 0 else (if x5 then (if x6 then (if x7 then -22 else (if x8 then -22 else 0)) else (if x7 then (if x9 then -22 else -21) else (if x8 then (if x9 then -22 else -21) else 0))) else (if x6 then (if x7 then -22 else (if x8 then -22 else 0)) else 0))))) else (if x2 then 0 else (if x3 then (if x4 then 0 else (if x5 then (if x6 then (if x7 then (if x9 then -1 else -2) else 0) else (if x7 then (if x8 then 0 else -1) else 0)) else 0)) else (if x4 then (if x5 then (if x6 then (if x7 then 0 else (if x8 then -1 else 0)) else (if x8 then (if x9 then 1 else 2) else 0)) else 0) else 0)))))

def allB (f : Bool -> Bool) : Bool := f false && f true

theorem allB_sound (f : Bool -> Bool) (h : allB f = true) (b : Bool) : f b = true := by
  simp only [allB, Bool.and_eq_true] at h
  cases b with
  | false => exact h.1
  | true => exact h.2

def checkPhiHexBounds : Bool :=
  allB fun a0 => allB fun a1 => allB fun a2 => allB fun a3 =>
  allB fun a4 => allB fun a5 => allB fun a6 => allB fun a7 =>
    decide (-25 ≤ phiHex60 a0 a1 a2 a3 a4 a5 a6 a7) && decide (phiHex60 a0 a1 a2 a3 a4 a5 a6 a7 ≤ 3)

def checkPhiSqBounds : Bool :=
  allB fun a0 => allB fun a1 => allB fun a2 => allB fun a3 =>
  allB fun a4 => allB fun a5 => allB fun a6 => allB fun a7 =>
  allB fun a8 => allB fun a9 =>
    decide (-25 ≤ phiSq60 a0 a1 a2 a3 a4 a5 a6 a7 a8 a9) && decide (phiSq60 a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 ≤ 3)

theorem phiHex60_bounds (x0 x1 x2 x3 x4 x5 x6 x7 : Bool) :
    -25 ≤ phiHex60 x0 x1 x2 x3 x4 x5 x6 x7 ∧ phiHex60 x0 x1 x2 x3 x4 x5 x6 x7 ≤ 3 := by
  have h : checkPhiHexBounds = true := by decide
  have h0 := allB_sound _ h x0
  have h1 := allB_sound _ h0 x1
  have h2 := allB_sound _ h1 x2
  have h3 := allB_sound _ h2 x3
  have h4 := allB_sound _ h3 x4
  have h5 := allB_sound _ h4 x5
  have h6 := allB_sound _ h5 x6
  have h7 := allB_sound _ h6 x7
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h7
  exact h7

theorem phiSq60_bounds (x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 : Bool) :
    -25 ≤ phiSq60 x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 ∧ phiSq60 x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 ≤ 3 := by
  have h : checkPhiSqBounds = true := by decide
  have h0 := allB_sound _ h x0
  have h1 := allB_sound _ h0 x1
  have h2 := allB_sound _ h1 x2
  have h3 := allB_sound _ h2 x3
  have h4 := allB_sound _ h3 x4
  have h5 := allB_sound _ h4 x5
  have h6 := allB_sound _ h5 x6
  have h7 := allB_sound _ h6 x7
  have h8 := allB_sound _ h7 x8
  have h9 := allB_sound _ h8 x9
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h9
  exact h9

/-- Global outgoing potential along edge `e` from vertex `v` for any code `C : V3464 -> Bool`. -/
def outKeyVal (C : V3464 -> Bool) (v : V3464) (e : Fin 4) : Int :=
  match e with
  | ⟨0, _⟩ => phiHex60 (C (fromRoot v b0V0)) (C (fromRoot v b1V0)) (C (fromRoot v b2V0)) (C (fromRoot v b4V0)) (C (fromRoot v b3V0)) (C (fromRoot v b5V0)) (C (fromRoot v b6V0)) (C (fromRoot v b7V0))
  | ⟨1, _⟩ => phiHex60 (C (fromRoot v b0V0)) (C (fromRoot v b2V0)) (C (fromRoot v b1V0)) (C (fromRoot v b3V0)) (C (fromRoot v b4V0)) (C (fromRoot v b8V0)) (C (fromRoot v b10V0)) (C (fromRoot v b9V0))
  | ⟨2, _⟩ => phiSq60 (C (fromRoot v b0V0)) (C (fromRoot v b3V0)) (C (fromRoot v b4V0)) (C (fromRoot v b2V0)) (C (fromRoot v b1V0)) (C (fromRoot v b11V0)) (C (fromRoot v b7V0)) (C (fromRoot v b9V0)) (C (fromRoot v b12V0)) (C (fromRoot v b6V0))
  | ⟨3, _⟩ => phiSq60 (C (fromRoot v b0V0)) (C (fromRoot v b4V0)) (C (fromRoot v b3V0)) (C (fromRoot v b1V0)) (C (fromRoot v b2V0)) (C (fromRoot v b12V0)) (C (fromRoot v b9V0)) (C (fromRoot v b7V0)) (C (fromRoot v b11V0)) (C (fromRoot v b10V0))

theorem outKeyVal_bounds (C : V3464 -> Bool) (v : V3464) (e : Fin 4) :
    -25 ≤ outKeyVal C v e ∧ outKeyVal C v e ≤ 3 := by
  rcases e with ⟨e, he⟩
  match e, he with
  | 0, _ | 1, _ => exact phiHex60_bounds _ _ _ _ _ _ _ _
  | 2, _ | 3, _ => exact phiSq60_bounds _ _ _ _ _ _ _ _ _ _

/-- Directed discharging flow (multiplied by 60) INTO vertex `v` across its `e`-th incident edge. -/
def dirFlow60 (C : V3464 -> Bool) (v : V3464) (e : Fin 4) : Int :=
  outKeyVal C (nbrAt v e) (revEdge e) - outKeyVal C v e

/-- Exact global antisymmetry on the ENTIRE infinite grid: flow(u -> v) + flow(v -> u) = 0! -/
theorem dirFlow60_antisym (C : V3464 -> Bool) (v : V3464) (e : Fin 4) :
    dirFlow60 C v e + dirFlow60 C (nbrAt v e) (revEdge e) = 0 := by
  simp only [dirFlow60, nbrAt_revEdge, revEdge_invol]
  omega

/-- Exact uniform magnitude bound on every directed edge flow: `|dirFlow60 C v e| <= 28`. -/
theorem dirFlow60_bounds (C : V3464 -> Bool) (v : V3464) (e : Fin 4) :
    -28 ≤ dirFlow60 C v e ∧ dirFlow60 C v e ≤ 28 := by
  have h1 := outKeyVal_bounds C (nbrAt v e) (revEdge e)
  have h2 := outKeyVal_bounds C v e
  simp only [dirFlow60]
  omega

/-- Global final charge (multiplied by 60) at vertex `v` on the infinite grid. -/
def globalCharge60 (C : V3464 -> Bool) (v : V3464) : Int :=
  (if C v then 60 else 0)
  + dirFlow60 C v ⟨0, by omega⟩
  + dirFlow60 C v ⟨1, by omega⟩
  + dirFlow60 C v ⟨2, by omega⟩
  + dirFlow60 C v ⟨3, by omega⟩

/-- Local 13-bit identifying-code validity predicate on B_2(v_0). -/
def validB2 (b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 : Bool) : Bool :=
  (b0 || b1 || b2 || b3 || b4)
  && (b0 || b1 || b5 || b6 || b7)
  && (b0 || b2 || b8 || b9 || b10)
  && (b0 || b3 || b4 || b7 || b11)
  && (b0 || b3 || b4 || b9 || b12)
  && (b2 || b3 || b4 || b5 || b6 || b7)
  && (b1 || b3 || b4 || b8 || b9 || b10)
  && (b1 || b2 || b7 || b11)
  && (b1 || b2 || b9 || b12)
  && (b1 || b2 || b5 || b6 || b7 || b8 || b9 || b10)
  && (b1 || b3 || b4 || b5 || b6 || b11)
  && (b1 || b3 || b4 || b5 || b6 || b7 || b9 || b12)
  && (b2 || b3 || b4 || b7 || b8 || b9 || b10 || b11)
  && (b2 || b3 || b4 || b8 || b10 || b12)
  && (b7 || b9 || b11 || b12)

/-- Local 13-bit final charge (multiplied by 60) at root `v_0`. -/
def localCharge60 (b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 : Bool) : Int :=
  (if b0 then (60 : Int) else 0)
  + (phiHex60 b1 b0 b5 b6 b7 b2 b4 b3 - phiHex60 b0 b1 b2 b4 b3 b5 b6 b7)
  + (phiHex60 b2 b0 b8 b10 b9 b1 b3 b4 - phiHex60 b0 b2 b1 b3 b4 b8 b10 b9)
  + (phiSq60 b3 b0 b4 b11 b7 b2 b1 b12 b9 b6 - phiSq60 b0 b3 b4 b2 b1 b11 b7 b9 b12 b6)
  + (phiSq60 b4 b0 b3 b12 b9 b1 b2 b11 b7 b10 - phiSq60 b0 b4 b3 b1 b2 b12 b9 b7 b11 b10)

/-- Exact count of locally valid patterns on B_2(v_0) via pure-kernel recursion (ZERO native_decide). -/
def sumB (f : Bool -> Nat) : Nat := f false + f true

def countValidB2 : Nat :=
  sumB fun b0 => sumB fun b1 => sumB fun b2 => sumB fun b3 =>
  sumB fun b4 => sumB fun b5 => sumB fun b6 => sumB fun b7 =>
  sumB fun b8 => sumB fun b9 => sumB fun b10 => sumB fun b11 =>
  sumB fun b12 => if validB2 b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 then 1 else 0

theorem countValidB2_eq : countValidB2 = 6016 := by decide

def checkAllValidGe22 : Bool :=
  allB fun a0 => allB fun a1 => allB fun a2 => allB fun a3 =>
  allB fun a4 => allB fun a5 => allB fun a6 => allB fun a7 =>
  allB fun a8 => allB fun a9 => allB fun a10 => allB fun a11 =>
  allB fun a12 =>
    !validB2 a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 ||
    decide (localCharge60 a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 ≥ 22)

/-- PURE-KERNEL EXHAUSTIVE DISCHARGING THEOREM (0 sorry, 0 native_decide, 0 axioms!):
    Every one of the 6,016 valid 13-bit B_2 patterns has `localCharge60 >= 22` (i.e. >= 11/30). -/
theorem all_valid_ge_22 (b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 : Bool)
    (hv : validB2 b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 = true) :
    localCharge60 b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 ≥ 22 := by
  have hall : checkAllValidGe22 = true := by decide
  have h0 := allB_sound _ hall b0
  have h1 := allB_sound _ h0 b1
  have h2 := allB_sound _ h1 b2
  have h3 := allB_sound _ h2 b3
  have h4 := allB_sound _ h3 b4
  have h5 := allB_sound _ h4 b5
  have h6 := allB_sound _ h5 b6
  have h7 := allB_sound _ h6 b7
  have h8 := allB_sound _ h7 b8
  have h9 := allB_sound _ h8 b9
  have h10 := allB_sound _ h9 b10
  have h11 := allB_sound _ h10 b11
  have h12 := allB_sound _ h11 b12
  rw [hv] at h12
  simpa using h12

private theorem nbrAt_b0_0 : nbrAt b0V0 ⟨0, by omega⟩ = b1V0 := by decide
private theorem nbrAt_b0_1 : nbrAt b0V0 ⟨1, by omega⟩ = b2V0 := by decide
private theorem nbrAt_b0_2 : nbrAt b0V0 ⟨2, by omega⟩ = b3V0 := by decide
private theorem nbrAt_b0_3 : nbrAt b0V0 ⟨3, by omega⟩ = b4V0 := by decide

/-- Exact bridge: `globalCharge60 C v` equals `localCharge60` on `fromRoot v` applied to `b0V0..b12V0`! -/
theorem globalCharge60_eq_local (C : V3464 -> Bool) (v : V3464) :
    globalCharge60 C v =
      localCharge60
        (C (fromRoot v b0V0)) (C (fromRoot v b1V0)) (C (fromRoot v b2V0)) (C (fromRoot v b3V0))
        (C (fromRoot v b4V0)) (C (fromRoot v b5V0)) (C (fromRoot v b6V0)) (C (fromRoot v b7V0))
        (C (fromRoot v b8V0)) (C (fromRoot v b9V0)) (C (fromRoot v b10V0)) (C (fromRoot v b11V0))
        (C (fromRoot v b12V0)) := by
  have hv0 : fromRoot v b0V0 = v := fromRoot_zero v
  have hn0 : nbrAt v ⟨0, by omega⟩ = fromRoot v b1V0 := by
    rw [← nbrAt_b0_0, fromRoot_nbrAt, hv0]
  have hn1 : nbrAt v ⟨1, by omega⟩ = fromRoot v b2V0 := by
    rw [← nbrAt_b0_1, fromRoot_nbrAt, hv0]
  have hn2 : nbrAt v ⟨2, by omega⟩ = fromRoot v b3V0 := by
    rw [← nbrAt_b0_2, fromRoot_nbrAt, hv0]
  have hn3 : nbrAt v ⟨3, by omega⟩ = fromRoot v b4V0 := by
    rw [← nbrAt_b0_3, fromRoot_nbrAt, hv0]
  simp only [globalCharge60, localCharge60, dirFlow60, outKeyVal, revEdge, hv0, hn0, hn1, hn2, hn3,
    fromRoot_comp, fr_b1_b0, fr_b1_b2, fr_b1_b1, fr_b1_b3, fr_b1_b4, fr_b1_b8, fr_b1_b10, fr_b1_b9, fr_b2_b0, fr_b2_b1, fr_b2_b2, fr_b2_b4, fr_b2_b3, fr_b2_b5, fr_b2_b6, fr_b2_b7, fr_b3_b0, fr_b3_b4, fr_b3_b3, fr_b3_b1, fr_b3_b2, fr_b3_b12, fr_b3_b9, fr_b3_b7, fr_b3_b11, fr_b3_b10, fr_b4_b0, fr_b4_b3, fr_b4_b4, fr_b4_b2, fr_b4_b1, fr_b4_b11, fr_b4_b7, fr_b4_b9, fr_b4_b12, fr_b4_b6]

/-- Generic separation witness lemma: if `fromRoot v u1 ≠ fromRoot v u2` under an identifying code `C`,
    then some vertex in the symmetric difference of `closedNbhd u1` and `closedNbhd u2` is a codeword! -/
private theorem sep_witness_in_diff (C : V3464 -> Bool)
    (hsep : ∀ u w : V3464, (∀ z : V3464, (z ∈ closedNbhd u ∧ C z = true) ↔ (z ∈ closedNbhd w ∧ C z = true)) → u = w)
    (v u1 u2 : V3464) (D : List V3464) (hne : fromRoot v u1 ≠ fromRoot v u2)
    (hcov : ∀ z, (z ∈ closedNbhd u1 ∧ z ∉ closedNbhd u2) ∨ (z ∈ closedNbhd u2 ∧ z ∉ closedNbhd u1) → z ∈ D) :
    ∃ z ∈ D, C (fromRoot v z) = true := by
  apply Classical.byContradiction
  intro hnone
  apply hne
  apply hsep (fromRoot v u1) (fromRoot v u2)
  intro w
  rw [← closedNbhd_fromRoot, ← closedNbhd_fromRoot]
  constructor
  · rintro ⟨hw1, hCw⟩
    rcases List.mem_map.mp hw1 with ⟨z, hz1, rfl⟩
    refine ⟨List.mem_map.mpr ⟨z, ?_, rfl⟩, hCw⟩
    apply Classical.byContradiction
    intro hz2
    exact hnone ⟨z, hcov z (Or.inl ⟨hz1, hz2⟩), hCw⟩
  · rintro ⟨hw2, hCw⟩
    rcases List.mem_map.mp hw2 with ⟨z, hz2, rfl⟩
    refine ⟨List.mem_map.mpr ⟨z, ?_, rfl⟩, hCw⟩
    apply Classical.byContradiction
    intro hz1
    exact hnone ⟨z, hcov z (Or.inr ⟨hz2, hz1⟩), hCw⟩

/-- Exact bridge: any identifying code `C` on the infinite grid satisfies `validB2` at EVERY vertex `v`! -/
theorem identifyingCode_validB2 (C : V3464 -> Bool) (hC : IsIdentifyingCode C) (v : V3464) :
    validB2
      (C (fromRoot v b0V0)) (C (fromRoot v b1V0)) (C (fromRoot v b2V0)) (C (fromRoot v b3V0))
      (C (fromRoot v b4V0)) (C (fromRoot v b5V0)) (C (fromRoot v b6V0)) (C (fromRoot v b7V0))
      (C (fromRoot v b8V0)) (C (fromRoot v b9V0)) (C (fromRoot v b10V0)) (C (fromRoot v b11V0))
      (C (fromRoot v b12V0)) = true := by
  rcases hC with ⟨hdom, hsep⟩
  have hdom0 : (C (fromRoot v b0V0) || C (fromRoot v b1V0) || C (fromRoot v b2V0) || C (fromRoot v b3V0) || C (fromRoot v b4V0)) = true := by
    have ⟨w, hw, hCw⟩ := hdom (fromRoot v b0V0)
    rw [← closedNbhd_fromRoot, closedNbhd_b0V0] at hw
    simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl | rfl | rfl <;> simp [hCw]
  have hdom1 : (C (fromRoot v b0V0) || C (fromRoot v b1V0) || C (fromRoot v b5V0) || C (fromRoot v b6V0) || C (fromRoot v b7V0)) = true := by
    have ⟨w, hw, hCw⟩ := hdom (fromRoot v b1V0)
    rw [← closedNbhd_fromRoot, closedNbhd_b1V0] at hw
    simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl | rfl | rfl <;> simp [hCw]
  have hdom2 : (C (fromRoot v b0V0) || C (fromRoot v b2V0) || C (fromRoot v b8V0) || C (fromRoot v b9V0) || C (fromRoot v b10V0)) = true := by
    have ⟨w, hw, hCw⟩ := hdom (fromRoot v b2V0)
    rw [← closedNbhd_fromRoot, closedNbhd_b2V0] at hw
    simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl | rfl | rfl <;> simp [hCw]
  have hdom3 : (C (fromRoot v b0V0) || C (fromRoot v b3V0) || C (fromRoot v b4V0) || C (fromRoot v b7V0) || C (fromRoot v b11V0)) = true := by
    have ⟨w, hw, hCw⟩ := hdom (fromRoot v b3V0)
    rw [← closedNbhd_fromRoot, closedNbhd_b3V0] at hw
    simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl | rfl | rfl <;> simp [hCw]
  have hdom4 : (C (fromRoot v b0V0) || C (fromRoot v b3V0) || C (fromRoot v b4V0) || C (fromRoot v b9V0) || C (fromRoot v b12V0)) = true := by
    have ⟨w, hw, hCw⟩ := hdom (fromRoot v b4V0)
    rw [← closedNbhd_fromRoot, closedNbhd_b4V0] at hw
    simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl | rfl | rfl <;> simp [hCw]
  have hsep0 : (C (fromRoot v b2V0) || C (fromRoot v b3V0) || C (fromRoot v b4V0) || C (fromRoot v b5V0) || C (fromRoot v b6V0) || C (fromRoot v b7V0)) = true := by
    have hne : fromRoot v b0V0 ≠ fromRoot v b1V0 := fun heq =>
      absurd (fromRoot_inj v b0V0 b1V0 heq) (by decide)
    have hcov : ∀ z, (z ∈ closedNbhd b0V0 ∧ z ∉ closedNbhd b1V0) ∨ (z ∈ closedNbhd b1V0 ∧ z ∉ closedNbhd b0V0) → z ∈ ([b2V0, b3V0, b4V0, b5V0, b6V0, b7V0] : List V3464) := by
      intro z hz
      rw [closedNbhd_b0V0, closedNbhd_b1V0] at hz
      rcases hz with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at h1
        rcases h1 with rfl | rfl | rfl | rfl | rfl <;> first | exact absurd (by decide) h2 | decide
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at h1
        rcases h1 with rfl | rfl | rfl | rfl | rfl <;> first | exact absurd (by decide) h2 | decide
    have hex := sep_witness_in_diff C hsep v b0V0 b1V0 [b2V0, b3V0, b4V0, b5V0, b6V0, b7V0] hne hcov
    rcases hex with ⟨z, hz, hCz⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
    rcases hz with rfl | rfl | rfl | rfl | rfl | rfl <;> simp [hCz]
  have hsep1 : (C (fromRoot v b1V0) || C (fromRoot v b3V0) || C (fromRoot v b4V0) || C (fromRoot v b8V0) || C (fromRoot v b9V0) || C (fromRoot v b10V0)) = true := by
    have hne : fromRoot v b0V0 ≠ fromRoot v b2V0 := fun heq =>
      absurd (fromRoot_inj v b0V0 b2V0 heq) (by decide)
    have hcov : ∀ z, (z ∈ closedNbhd b0V0 ∧ z ∉ closedNbhd b2V0) ∨ (z ∈ closedNbhd b2V0 ∧ z ∉ closedNbhd b0V0) → z ∈ ([b1V0, b3V0, b4V0, b8V0, b9V0, b10V0] : List V3464) := by
      intro z hz
      rw [closedNbhd_b0V0, closedNbhd_b2V0] at hz
      rcases hz with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at h1
        rcases h1 with rfl | rfl | rfl | rfl | rfl <;> first | exact absurd (by decide) h2 | decide
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at h1
        rcases h1 with rfl | rfl | rfl | rfl | rfl <;> first | exact absurd (by decide) h2 | decide
    have hex := sep_witness_in_diff C hsep v b0V0 b2V0 [b1V0, b3V0, b4V0, b8V0, b9V0, b10V0] hne hcov
    rcases hex with ⟨z, hz, hCz⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
    rcases hz with rfl | rfl | rfl | rfl | rfl | rfl <;> simp [hCz]
  have hsep2 : (C (fromRoot v b1V0) || C (fromRoot v b2V0) || C (fromRoot v b7V0) || C (fromRoot v b11V0)) = true := by
    have hne : fromRoot v b0V0 ≠ fromRoot v b3V0 := fun heq =>
      absurd (fromRoot_inj v b0V0 b3V0 heq) (by decide)
    have hcov : ∀ z, (z ∈ closedNbhd b0V0 ∧ z ∉ closedNbhd b3V0) ∨ (z ∈ closedNbhd b3V0 ∧ z ∉ closedNbhd b0V0) → z ∈ ([b1V0, b2V0, b7V0, b11V0] : List V3464) := by
      intro z hz
      rw [closedNbhd_b0V0, closedNbhd_b3V0] at hz
      rcases hz with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at h1
        rcases h1 with rfl | rfl | rfl | rfl | rfl <;> first | exact absurd (by decide) h2 | decide
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at h1
        rcases h1 with rfl | rfl | rfl | rfl | rfl <;> first | exact absurd (by decide) h2 | decide
    have hex := sep_witness_in_diff C hsep v b0V0 b3V0 [b1V0, b2V0, b7V0, b11V0] hne hcov
    rcases hex with ⟨z, hz, hCz⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
    rcases hz with rfl | rfl | rfl | rfl <;> simp [hCz]
  have hsep3 : (C (fromRoot v b1V0) || C (fromRoot v b2V0) || C (fromRoot v b9V0) || C (fromRoot v b12V0)) = true := by
    have hne : fromRoot v b0V0 ≠ fromRoot v b4V0 := fun heq =>
      absurd (fromRoot_inj v b0V0 b4V0 heq) (by decide)
    have hcov : ∀ z, (z ∈ closedNbhd b0V0 ∧ z ∉ closedNbhd b4V0) ∨ (z ∈ closedNbhd b4V0 ∧ z ∉ closedNbhd b0V0) → z ∈ ([b1V0, b2V0, b9V0, b12V0] : List V3464) := by
      intro z hz
      rw [closedNbhd_b0V0, closedNbhd_b4V0] at hz
      rcases hz with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at h1
        rcases h1 with rfl | rfl | rfl | rfl | rfl <;> first | exact absurd (by decide) h2 | decide
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at h1
        rcases h1 with rfl | rfl | rfl | rfl | rfl <;> first | exact absurd (by decide) h2 | decide
    have hex := sep_witness_in_diff C hsep v b0V0 b4V0 [b1V0, b2V0, b9V0, b12V0] hne hcov
    rcases hex with ⟨z, hz, hCz⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
    rcases hz with rfl | rfl | rfl | rfl <;> simp [hCz]
  have hsep4 : (C (fromRoot v b1V0) || C (fromRoot v b2V0) || C (fromRoot v b5V0) || C (fromRoot v b6V0) || C (fromRoot v b7V0) || C (fromRoot v b8V0) || C (fromRoot v b9V0) || C (fromRoot v b10V0)) = true := by
    have hne : fromRoot v b1V0 ≠ fromRoot v b2V0 := fun heq =>
      absurd (fromRoot_inj v b1V0 b2V0 heq) (by decide)
    have hcov : ∀ z, (z ∈ closedNbhd b1V0 ∧ z ∉ closedNbhd b2V0) ∨ (z ∈ closedNbhd b2V0 ∧ z ∉ closedNbhd b1V0) → z ∈ ([b1V0, b2V0, b5V0, b6V0, b7V0, b8V0, b9V0, b10V0] : List V3464) := by
      intro z hz
      rw [closedNbhd_b1V0, closedNbhd_b2V0] at hz
      rcases hz with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at h1
        rcases h1 with rfl | rfl | rfl | rfl | rfl <;> first | exact absurd (by decide) h2 | decide
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at h1
        rcases h1 with rfl | rfl | rfl | rfl | rfl <;> first | exact absurd (by decide) h2 | decide
    have hex := sep_witness_in_diff C hsep v b1V0 b2V0 [b1V0, b2V0, b5V0, b6V0, b7V0, b8V0, b9V0, b10V0] hne hcov
    rcases hex with ⟨z, hz, hCz⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
    rcases hz with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp [hCz]
  have hsep5 : (C (fromRoot v b1V0) || C (fromRoot v b3V0) || C (fromRoot v b4V0) || C (fromRoot v b5V0) || C (fromRoot v b6V0) || C (fromRoot v b11V0)) = true := by
    have hne : fromRoot v b1V0 ≠ fromRoot v b3V0 := fun heq =>
      absurd (fromRoot_inj v b1V0 b3V0 heq) (by decide)
    have hcov : ∀ z, (z ∈ closedNbhd b1V0 ∧ z ∉ closedNbhd b3V0) ∨ (z ∈ closedNbhd b3V0 ∧ z ∉ closedNbhd b1V0) → z ∈ ([b1V0, b3V0, b4V0, b5V0, b6V0, b11V0] : List V3464) := by
      intro z hz
      rw [closedNbhd_b1V0, closedNbhd_b3V0] at hz
      rcases hz with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at h1
        rcases h1 with rfl | rfl | rfl | rfl | rfl <;> first | exact absurd (by decide) h2 | decide
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at h1
        rcases h1 with rfl | rfl | rfl | rfl | rfl <;> first | exact absurd (by decide) h2 | decide
    have hex := sep_witness_in_diff C hsep v b1V0 b3V0 [b1V0, b3V0, b4V0, b5V0, b6V0, b11V0] hne hcov
    rcases hex with ⟨z, hz, hCz⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
    rcases hz with rfl | rfl | rfl | rfl | rfl | rfl <;> simp [hCz]
  have hsep6 : (C (fromRoot v b1V0) || C (fromRoot v b3V0) || C (fromRoot v b4V0) || C (fromRoot v b5V0) || C (fromRoot v b6V0) || C (fromRoot v b7V0) || C (fromRoot v b9V0) || C (fromRoot v b12V0)) = true := by
    have hne : fromRoot v b1V0 ≠ fromRoot v b4V0 := fun heq =>
      absurd (fromRoot_inj v b1V0 b4V0 heq) (by decide)
    have hcov : ∀ z, (z ∈ closedNbhd b1V0 ∧ z ∉ closedNbhd b4V0) ∨ (z ∈ closedNbhd b4V0 ∧ z ∉ closedNbhd b1V0) → z ∈ ([b1V0, b3V0, b4V0, b5V0, b6V0, b7V0, b9V0, b12V0] : List V3464) := by
      intro z hz
      rw [closedNbhd_b1V0, closedNbhd_b4V0] at hz
      rcases hz with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at h1
        rcases h1 with rfl | rfl | rfl | rfl | rfl <;> first | exact absurd (by decide) h2 | decide
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at h1
        rcases h1 with rfl | rfl | rfl | rfl | rfl <;> first | exact absurd (by decide) h2 | decide
    have hex := sep_witness_in_diff C hsep v b1V0 b4V0 [b1V0, b3V0, b4V0, b5V0, b6V0, b7V0, b9V0, b12V0] hne hcov
    rcases hex with ⟨z, hz, hCz⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
    rcases hz with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp [hCz]
  have hsep7 : (C (fromRoot v b2V0) || C (fromRoot v b3V0) || C (fromRoot v b4V0) || C (fromRoot v b7V0) || C (fromRoot v b8V0) || C (fromRoot v b9V0) || C (fromRoot v b10V0) || C (fromRoot v b11V0)) = true := by
    have hne : fromRoot v b2V0 ≠ fromRoot v b3V0 := fun heq =>
      absurd (fromRoot_inj v b2V0 b3V0 heq) (by decide)
    have hcov : ∀ z, (z ∈ closedNbhd b2V0 ∧ z ∉ closedNbhd b3V0) ∨ (z ∈ closedNbhd b3V0 ∧ z ∉ closedNbhd b2V0) → z ∈ ([b2V0, b3V0, b4V0, b7V0, b8V0, b9V0, b10V0, b11V0] : List V3464) := by
      intro z hz
      rw [closedNbhd_b2V0, closedNbhd_b3V0] at hz
      rcases hz with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at h1
        rcases h1 with rfl | rfl | rfl | rfl | rfl <;> first | exact absurd (by decide) h2 | decide
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at h1
        rcases h1 with rfl | rfl | rfl | rfl | rfl <;> first | exact absurd (by decide) h2 | decide
    have hex := sep_witness_in_diff C hsep v b2V0 b3V0 [b2V0, b3V0, b4V0, b7V0, b8V0, b9V0, b10V0, b11V0] hne hcov
    rcases hex with ⟨z, hz, hCz⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
    rcases hz with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp [hCz]
  have hsep8 : (C (fromRoot v b2V0) || C (fromRoot v b3V0) || C (fromRoot v b4V0) || C (fromRoot v b8V0) || C (fromRoot v b10V0) || C (fromRoot v b12V0)) = true := by
    have hne : fromRoot v b2V0 ≠ fromRoot v b4V0 := fun heq =>
      absurd (fromRoot_inj v b2V0 b4V0 heq) (by decide)
    have hcov : ∀ z, (z ∈ closedNbhd b2V0 ∧ z ∉ closedNbhd b4V0) ∨ (z ∈ closedNbhd b4V0 ∧ z ∉ closedNbhd b2V0) → z ∈ ([b2V0, b3V0, b4V0, b8V0, b10V0, b12V0] : List V3464) := by
      intro z hz
      rw [closedNbhd_b2V0, closedNbhd_b4V0] at hz
      rcases hz with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at h1
        rcases h1 with rfl | rfl | rfl | rfl | rfl <;> first | exact absurd (by decide) h2 | decide
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at h1
        rcases h1 with rfl | rfl | rfl | rfl | rfl <;> first | exact absurd (by decide) h2 | decide
    have hex := sep_witness_in_diff C hsep v b2V0 b4V0 [b2V0, b3V0, b4V0, b8V0, b10V0, b12V0] hne hcov
    rcases hex with ⟨z, hz, hCz⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
    rcases hz with rfl | rfl | rfl | rfl | rfl | rfl <;> simp [hCz]
  have hsep9 : (C (fromRoot v b7V0) || C (fromRoot v b9V0) || C (fromRoot v b11V0) || C (fromRoot v b12V0)) = true := by
    have hne : fromRoot v b3V0 ≠ fromRoot v b4V0 := fun heq =>
      absurd (fromRoot_inj v b3V0 b4V0 heq) (by decide)
    have hcov : ∀ z, (z ∈ closedNbhd b3V0 ∧ z ∉ closedNbhd b4V0) ∨ (z ∈ closedNbhd b4V0 ∧ z ∉ closedNbhd b3V0) → z ∈ ([b7V0, b9V0, b11V0, b12V0] : List V3464) := by
      intro z hz
      rw [closedNbhd_b3V0, closedNbhd_b4V0] at hz
      rcases hz with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at h1
        rcases h1 with rfl | rfl | rfl | rfl | rfl <;> first | exact absurd (by decide) h2 | decide
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at h1
        rcases h1 with rfl | rfl | rfl | rfl | rfl <;> first | exact absurd (by decide) h2 | decide
    have hex := sep_witness_in_diff C hsep v b3V0 b4V0 [b7V0, b9V0, b11V0, b12V0] hne hcov
    rcases hex with ⟨z, hz, hCz⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
    rcases hz with rfl | rfl | rfl | rfl <;> simp [hCz]
  simp only [validB2, Bool.and_eq_true]
  exact ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hdom0, hdom1⟩, hdom2⟩, hdom3⟩, hdom4⟩, hsep0⟩, hsep1⟩, hsep2⟩, hsep3⟩, hsep4⟩, hsep5⟩, hsep6⟩, hsep7⟩, hsep8⟩, hsep9⟩

/-- MAIN INFINITE-GRID POINTWISE LOWER BOUND:
    For EVERY identifying code `C` on 3.4.6.4 and EVERY vertex `v`, `globalCharge60 C v >= 22`. -/
theorem every_vertex_charge_ge_22 (C : V3464 -> Bool) (hC : IsIdentifyingCode C) (v : V3464) :
    globalCharge60 C v ≥ 22 := by
  rw [globalCharge60_eq_local]
  exact all_valid_ge_22 _ _ _ _ _ _ _ _ _ _ _ _ _ (identifyingCode_validB2 C hC v)

-- ===========================================================================
-- PART IV: FINITE-REGION TELESCOPING CONSERVATION & BOX DENSITY LOWER BOUND
-- ===========================================================================

def edgeList4 : List (Fin 4) := [⟨0, by omega⟩, ⟨1, by omega⟩, ⟨2, by omega⟩, ⟨3, by omega⟩]

def sumInt (xs : List Int) : Int := xs.foldl (· + ·) 0

private theorem sumInt_cons (a : Int) (xs : List Int) : sumInt (a :: xs) = a + sumInt xs := by
  have h : ∀ (init : Int) (ys : List Int), ys.foldl (· + ·) init = init + ys.foldl (· + ·) 0 := by
    intro init ys
    induction ys generalizing init with
    | nil => simp
    | cons y rest ih =>
      simp only [List.foldl_cons]
      rw [ih (init + y), ih (0 + y)]
      omega
  simp only [sumInt, List.foldl_cons]
  rw [h (0 + a) xs]
  omega

private theorem sumInt_append (xs ys : List Int) : sumInt (xs ++ ys) = sumInt xs + sumInt ys := by
  induction xs with
  | nil => simp [sumInt]
  | cons a rest ih => simp only [List.cons_append, sumInt_cons, ih]; omega

private theorem sumInt_ge_of_forall {α : Type} (xs : List α) (f : α -> Int) (c : Int)
    (h : ∀ x ∈ xs, f x ≥ c) : sumInt (xs.map f) ≥ c * (xs.length : Int) := by
  induction xs with
  | nil => simp [sumInt]
  | cons a rest ih =>
    simp only [List.map_cons, sumInt_cons, List.length_cons]
    have ha : f a ≥ c := h a List.mem_cons_self
    have hr := ih (fun x hx => h x (List.mem_cons_of_mem a hx))
    have hmul : c * ((rest.length + 1 : Nat) : Int) = c * (rest.length : Int) + c := by
      rw [Int.natCast_add, Int.mul_add]; simp
    omega

private theorem sumInt_le_const {α : Type} (xs : List α) (f : α -> Int) (M : Int)
    (h : ∀ x ∈ xs, f x ≤ M) : sumInt (xs.map f) ≤ M * (xs.length : Int) := by
  induction xs with
  | nil => simp [sumInt]
  | cons a rest ih =>
    simp only [List.map_cons, sumInt_cons, List.length_cons]
    have ha : f a ≤ M := h a List.mem_cons_self
    have hr := ih (fun x hx => h x (List.mem_cons_of_mem a hx))
    have hmul : M * ((rest.length + 1 : Nat) : Int) = M * (rest.length : Int) + M := by
      rw [Int.natCast_add, Int.mul_add]; simp
    omega

/-- All directed half-edges `(v, e)` originating inside `S`. -/
def allHalfEdges (S : List V3464) : List (V3464 × Fin 4) :=
  S.flatMap fun v => edgeList4.map fun e => (v, e)

/-- Boundary half-edges `(v, e)` with `v ∈ S` and `nbrAt v e ∉ S`. -/
def boundaryHalfEdges (S : List V3464) : List (V3464 × Fin 4) :=
  (allHalfEdges S).filter fun ve => !(S.contains (nbrAt ve.1 ve.2))

/-- Internal half-edges `(v, e)` with `v ∈ S` and `nbrAt v e ∈ S`. -/
def internalHalfEdges (S : List V3464) : List (V3464 × Fin 4) :=
  (allHalfEdges S).filter fun ve => S.contains (nbrAt ve.1 ve.2)

private theorem sumInt_map_split {α : Type} (xs : List α) (p : α -> Bool) (f : α -> Int) :
    sumInt (xs.map f) = sumInt ((xs.filter p).map f) + sumInt ((xs.filter (fun x => !p x)).map f) := by
  induction xs with
  | nil => simp [sumInt]
  | cons a rest ih =>
    cases hp : p a
    · simp only [List.map_cons, List.filter_cons, hp, Bool.false_eq_true, Bool.not_false,
        ite_true, ite_false, sumInt_cons, ih]; omega
    · simp only [List.map_cons, List.filter_cons, hp, Bool.false_eq_true, Bool.not_true,
        ite_true, ite_false, sumInt_cons, ih]; omega

private theorem sumInt_nil : sumInt [] = 0 := rfl

private theorem sumInt_vertex_flows (C : V3464 -> Bool) (S : List V3464) :
    sumInt (S.map fun v => globalCharge60 C v) =
      60 * ((S.filter C).length : Int) +
      sumInt ((allHalfEdges S).map fun ve => dirFlow60 C ve.1 ve.2) := by
  induction S with
  | nil => simp [sumInt, allHalfEdges]
  | cons a rest ih =>
    simp only [List.map_cons, sumInt_cons, allHalfEdges, List.flatMap_cons, List.map_append, sumInt_append,
      edgeList4, List.map_nil, sumInt_nil, ih]
    cases hCa : C a
    · simp only [List.filter_cons, hCa, Bool.false_eq_true, ite_false, globalCharge60]; omega
    · simp only [List.filter_cons, hCa, ite_true, List.length_cons, globalCharge60]; omega

/-- Reverse-edge involution on directed half-edges: `(v, e) -> (nbrAt v e, revEdge e)`. -/
def flipHE (ve : V3464 × Fin 4) : V3464 × Fin 4 :=
  (nbrAt ve.1 ve.2, revEdge ve.2)

theorem flipHE_invol (ve : V3464 × Fin 4) : flipHE (flipHE ve) = ve := by
  rcases ve with ⟨v, e⟩
  simp only [flipHE, nbrAt_revEdge, revEdge_invol]

private theorem sumInt_perm_eq {α : Type} (xs ys : List α) (h : List.Perm xs ys) (f : α -> Int) :
    sumInt (xs.map f) = sumInt (ys.map f) := by
  induction h with
  | nil => rfl
  | cons a _ ih => simp only [List.map_cons, sumInt_cons, ih]
  | swap a b rest => simp only [List.map_cons, sumInt_cons]; omega
  | trans _ _ ih1 ih2 => exact ih1.trans ih2

private theorem nodup_allHalfEdges (S : List V3464) (hS : S.Nodup) : (allHalfEdges S).Nodup := by
  induction S with
  | nil => simp [allHalfEdges]
  | cons a rest ih =>
    simp only [List.nodup_cons] at hS
    simp only [allHalfEdges, List.flatMap_cons, edgeList4, List.map_cons, List.map_nil, List.cons_append, List.nil_append, List.nodup_cons]
    have hrest := ih hS.2
    have hnot : ∀ e : Fin 4, (a, e) ∉ allHalfEdges rest := by
      intro e hmem
      simp only [allHalfEdges, List.mem_flatMap, List.mem_map] at hmem
      rcases hmem with ⟨v, hv, _, _, heq⟩
      have : v = a := congrArg Prod.fst heq
      subst this; exact hS.1 hv
    refine ⟨?_, ?_, ?_, ?_, hrest⟩
    · intro hm; simp only [List.mem_cons] at hm
      rcases hm with h | h | h | h
      · cases h
      · cases h
      · cases h
      · exact hnot ⟨0, by omega⟩ h
    · intro hm; simp only [List.mem_cons] at hm
      rcases hm with h | h | h
      · cases h
      · cases h
      · exact hnot ⟨1, by omega⟩ h
    · intro hm; simp only [List.mem_cons] at hm
      rcases hm with h | h
      · cases h
      · exact hnot ⟨2, by omega⟩ h
    · exact hnot ⟨3, by omega⟩

private theorem flipHE_mem_internal (S : List V3464) (ve : V3464 × Fin 4)
    (h : ve ∈ internalHalfEdges S) : flipHE ve ∈ internalHalfEdges S := by
  rcases ve with ⟨v, e⟩
  simp only [internalHalfEdges, allHalfEdges, List.mem_filter, List.mem_flatMap, List.mem_map,
    List.contains_eq_mem, decide_eq_true_eq] at h ⊢
  rcases h with ⟨⟨v', hv', e', he', heq⟩, hnbr⟩
  cases heq
  refine ⟨⟨nbrAt v e, hnbr, revEdge e, ?_, rfl⟩, ?_⟩
  · rcases e with ⟨e, he⟩
    match e, he with
    | 0, _ | 1, _ | 2, _ | 3, _ => simp [revEdge, edgeList4]
  · simp only [flipHE, nbrAt_revEdge]; exact hv'

private theorem nodup_map_of_inj {α β : Type} (f : α -> β) (hf : ∀ a b, f a = f b → a = b)
    (xs : List α) (hxs : xs.Nodup) : (xs.map f).Nodup := by
  induction xs with
  | nil => simp
  | cons a rest ih =>
    simp only [List.nodup_cons] at hxs
    simp only [List.map_cons, List.nodup_cons]
    refine ⟨?_, ih hxs.2⟩
    intro hm
    rcases List.mem_map.mp hm with ⟨b, hb, hba⟩
    have := hf b a hba
    subst this; exact hxs.1 hb

private theorem internalHalfEdges_perm_flip (S : List V3464) (hS : S.Nodup) :
    List.Perm (internalHalfEdges S) ((internalHalfEdges S).map flipHE) := by
  have hnd : (internalHalfEdges S).Nodup := (nodup_allHalfEdges S hS).filter _
  have hnd2 : ((internalHalfEdges S).map flipHE).Nodup := by
    apply nodup_map_of_inj flipHE _ _ hnd
    intro x y hxy
    have := congrArg flipHE hxy
    simpa [flipHE_invol] using this
  apply (List.perm_ext_iff_of_nodup hnd hnd2).mpr
  intro x
  constructor
  · intro hx
    rw [List.mem_map]
    exact ⟨flipHE x, flipHE_mem_internal S x hx, flipHE_invol x⟩
  · intro hx
    rcases List.mem_map.mp hx with ⟨y, hy, rfl⟩
    exact flipHE_mem_internal S y hy

private theorem sumInt_add_maps {α : Type} (xs : List α) (f g : α -> Int) :
    sumInt (xs.map f) + sumInt (xs.map g) = sumInt (xs.map fun x => f x + g x) := by
  induction xs with
  | nil => simp [sumInt]
  | cons a rest ih => simp only [List.map_cons, sumInt_cons, ← ih]; omega

private theorem sumInt_zeros {α : Type} (xs : List α) (f : α -> Int) (h : ∀ x ∈ xs, f x = 0) :
    sumInt (xs.map f) = 0 := by
  induction xs with
  | nil => rfl
  | cons a rest ih =>
    simp only [List.map_cons, sumInt_cons, h a List.mem_cons_self, ih (fun x hx => h x (List.mem_cons_of_mem a hx))]
    omega

/-- Exact internal-edge cancellation: for ANY code `C` and ANY nodup finite region `S`,
    the sum of all internal edge flows equals ZERO identically! -/
theorem internalFlow60_eq_zero (C : V3464 -> Bool) (S : List V3464) (hS : S.Nodup) :
    sumInt ((internalHalfEdges S).map fun ve => dirFlow60 C ve.1 ve.2) = 0 := by
  let I := internalHalfEdges S
  let f : V3464 × Fin 4 -> Int := fun ve => dirFlow60 C ve.1 ve.2
  have hperm := sumInt_perm_eq I (I.map flipHE) (internalHalfEdges_perm_flip S hS) f
  rw [List.map_map] at hperm
  have h2 : sumInt (I.map f) + sumInt (I.map f) = 0 := by
    calc sumInt (I.map f) + sumInt (I.map f)
        = sumInt (I.map f) + sumInt (I.map (f ∘ flipHE)) := by rw [← hperm]
      _ = sumInt (I.map fun ve => f ve + f (flipHE ve)) := sumInt_add_maps I f (f ∘ flipHE)
      _ = 0 := sumInt_zeros I _ (fun ve _ => dirFlow60_antisym C ve.1 ve.2)
  change sumInt (I.map f) = 0
  omega

/-- MAIN FINITE-REGION DENSITY BOUND ON INFINITE GRID 3.4.6.4:
    For EVERY identifying code `C` and EVERY nodup finite vertex set `S`,
      22 * |S| <= 60 * |S cap C| + 28 * |boundaryHalfEdges S|. -/
theorem finite_region_density_bound (C : V3464 -> Bool) (hC : IsIdentifyingCode C)
    (S : List V3464) (hS : S.Nodup) :
    22 * (S.length : Int) ≤ 60 * ((S.filter C).length : Int) + 28 * ((boundaryHalfEdges S).length : Int) := by
  have hlow : sumInt (S.map fun v => globalCharge60 C v) ≥ 22 * (S.length : Int) :=
    sumInt_ge_of_forall S (globalCharge60 C) 22 (fun v _ => every_vertex_charge_ge_22 C hC v)
  have hsplit := sumInt_vertex_flows C S
  have hedge := sumInt_map_split (allHalfEdges S) (fun ve => S.contains (nbrAt ve.1 ve.2)) (fun ve => dirFlow60 C ve.1 ve.2)
  have hint := internalFlow60_eq_zero C S hS
  have hbdry : sumInt ((boundaryHalfEdges S).map fun ve => dirFlow60 C ve.1 ve.2) ≤ 28 * ((boundaryHalfEdges S).length : Int) :=
    sumInt_le_const (boundaryHalfEdges S) (fun ve => dirFlow60 C ve.1 ve.2) 28 (fun ve _ => (dirFlow60_bounds C ve.1 ve.2).2)
  change sumInt ((allHalfEdges S).map fun ve => dirFlow60 C ve.1 ve.2) =
      sumInt ((internalHalfEdges S).map fun ve => dirFlow60 C ve.1 ve.2) +
      sumInt ((boundaryHalfEdges S).map fun ve => dirFlow60 C ve.1 ve.2) at hedge
  omega

/-- Concrete N x N cell box `[0..N-1] x [0..N-1] x Fin 6` (size `6 * N^2`). -/
def fin6List : List (Fin 6) :=
  [⟨0, by omega⟩, ⟨1, by omega⟩, ⟨2, by omega⟩, ⟨3, by omega⟩, ⟨4, by omega⟩, ⟨5, by omega⟩]

def boxN (N : Nat) : List V3464 :=
  (List.range N).flatMap fun (i : Nat) =>
    (List.range N).flatMap fun (j : Nat) =>
      fin6List.map fun k => ((i : Int), (j : Int), k)

private theorem sum_map_const {α : Type} (xs : List α) (c : Nat) :
    (xs.map fun _ => c).sum = xs.length * c := by
  induction xs with
  | nil => simp
  | cons _ rest ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons, ih]
    rw [Nat.add_mul]; omega

theorem boxN_len (N : Nat) : (boxN N).length = 6 * N * N := by
  simp only [boxN, List.length_flatMap, List.length_map, fin6List, List.length_cons, List.length_nil,
    sum_map_const, List.length_range]
  have : N * (N * 6) = 6 * N * N := by
    rw [Nat.mul_comm N 6, ← Nat.mul_assoc, Nat.mul_comm N 6]
  omega

theorem mem_boxN_iff (N : Nat) (v : V3464) :
    v ∈ boxN N ↔ (0 ≤ v.1 ∧ v.1 < (N : Int) ∧ 0 ≤ v.2.1 ∧ v.2.1 < (N : Int)) := by
  rcases v with ⟨i, j, ⟨k, hk⟩⟩
  simp only [boxN, List.mem_flatMap, List.mem_range, List.mem_map]
  constructor
  · rintro ⟨a, ha, b, hb, k', _, heq⟩
    simp only [Prod.mk.injEq] at heq
    rcases heq with ⟨rfl, rfl, _⟩
    omega
  · rintro ⟨hi0, hiN, hj0, hjN⟩
    refine ⟨i.toNat, by omega, j.toNat, by omega, ⟨k, hk⟩, ?_, ?_⟩
    · match k, hk with
      | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ => simp [fin6List]
    · exact v3464_eq (by omega) (by omega) rfl

private theorem nodup_flatMap_disjoint {α β : Type} (xs : List α) (f : α -> List β)
    (hxs : xs.Nodup) (hf : ∀ a ∈ xs, (f a).Nodup)
    (hdisj : ∀ a ∈ xs, ∀ b ∈ xs, a ≠ b → ∀ y, y ∈ f a → y ∉ f b) :
    (xs.flatMap f).Nodup := by
  induction xs with
  | nil => simp
  | cons a rest ih =>
    simp only [List.nodup_cons] at hxs
    simp only [List.flatMap_cons]
    rw [List.nodup_append]
    refine ⟨hf a List.mem_cons_self, ih hxs.2 (fun x hx => hf x (List.mem_cons_of_mem a hx))
      (fun x hx y hy hxy => hdisj x (List.mem_cons_of_mem a hx) y (List.mem_cons_of_mem a hy) hxy), ?_⟩
    intro z hza w hzw heq
    subst heq
    rcases List.mem_flatMap.mp hzw with ⟨b, hb, hzb⟩
    have hne : a ≠ b := fun heq2 => hxs.1 (heq2 ▸ hb)
    exact hdisj a List.mem_cons_self b (List.mem_cons_of_mem a hb) hne z hza hzb

theorem boxN_nodup (N : Nat) : (boxN N).Nodup := by
  apply nodup_flatMap_disjoint (List.range N) _ List.nodup_range
  · intro i _
    apply nodup_flatMap_disjoint (List.range N) _ List.nodup_range
    · intro j _
      apply nodup_map_of_inj
      · intro k1 k2 heq; exact (Prod.mk.inj (Prod.mk.inj heq).2).2
      · decide
    · intro j1 _ j2 _ hne z hz1 hz2
      rcases List.mem_map.mp hz1 with ⟨_, _, rfl⟩
      rcases List.mem_map.mp hz2 with ⟨_, _, heq⟩
      have h1 : (j2 : Int) = (j1 : Int) := (Prod.mk.inj (Prod.mk.inj heq).2).1
      omega
  · intro i1 _ i2 _ hne z hz1 hz2
    rcases List.mem_flatMap.mp hz1 with ⟨_, _, hz1'⟩
    rcases List.mem_map.mp hz1' with ⟨_, _, rfl⟩
    rcases List.mem_flatMap.mp hz2 with ⟨_, _, hz2'⟩
    rcases List.mem_map.mp hz2' with ⟨_, _, heq⟩
    have h1 : (i2 : Int) = (i1 : Int) := (Prod.mk.inj heq).1
    omega

private def isPerim (N : Nat) (v : V3464) : Bool :=
  decide (v.1 == 0 || v.1 == (N : Int) - 1 || v.2.1 == 0 || v.2.1 == (N : Int) - 1)

private theorem boundary_is_perim (N : Nat) (v : V3464) (e : Fin 4)
    (hv : v ∈ boxN N) (hout : nbrAt v e ∉ boxN N) : isPerim N v = true := by
  rw [mem_boxN_iff] at hv hout
  rcases v with ⟨i, j, ⟨k, hk⟩⟩
  rcases e with ⟨e, he⟩
  simp only [isPerim, decide_eq_true_eq, Bool.or_eq_true, beq_iff_eq]
  match k, hk, e, he with
  | 0, _, 0, _ | 0, _, 1, _ | 0, _, 2, _ | 0, _, 3, _
  | 1, _, 0, _ | 1, _, 1, _ | 1, _, 2, _ | 1, _, 3, _
  | 2, _, 0, _ | 2, _, 1, _ | 2, _, 2, _ | 2, _, 3, _
  | 3, _, 0, _ | 3, _, 1, _ | 3, _, 2, _ | 3, _, 3, _
  | 4, _, 0, _ | 4, _, 1, _ | 4, _, 2, _ | 4, _, 3, _
  | 5, _, 0, _ | 5, _, 1, _ | 5, _, 2, _ | 5, _, 3, _ =>
    simp only [nbrAt, nextFin6, prevFin6, add4Fin6, add2Fin6, dirX, dirY] at hv hout
    omega

private theorem filter_length_le_of_imp {α : Type} (xs : List α) (p q : α -> Bool)
    (h : ∀ x ∈ xs, p x = true → q x = true) : (xs.filter p).length ≤ (xs.filter q).length := by
  induction xs with
  | nil => simp
  | cons a rest ih =>
    have ihr := ih (fun x hx => h x (List.mem_cons_of_mem a hx))
    cases hp : p a
    · simp only [List.filter_cons, hp]
      cases hq : q a
      · simp only [Bool.false_eq_true, ite_false]; omega
      · simp only [Bool.false_eq_true, ite_false, ite_true, List.length_cons]; omega
    · have hq : q a = true := h a List.mem_cons_self hp
      simp only [List.filter_cons, hp, hq, ite_true, List.length_cons]
      omega

private theorem range_filter_eq_le (N : Nat) (c : Nat) :
    ((List.range N).filter fun x => decide (x == c)).length ≤ 1 := by
  have hsub : ∀ (m : Nat), ((List.range m).filter fun x => decide (x == c)).length ≤ 1 := by
    intro m
    induction m with
    | zero => simp
    | succ k ih =>
      rw [List.range_succ, List.filter_append, List.length_append]
      simp only [List.filter_cons, List.filter_nil, beq_iff_eq]
      by_cases hkc : k = c
      · subst hkc
        have hzero : ((List.range k).filter fun x => decide (x = k)).length = 0 := by
          rw [List.length_eq_zero_iff, List.filter_eq_nil_iff]
          intro x hx; rw [List.mem_range] at hx; simp; omega
        simp [hzero]
      · have hf : decide (k = c) = false := by simp [hkc]
        simp only [beq_iff_eq] at ih
        simp [hf, ih]
  exact hsub N

private theorem boxN_perim_le (N : Nat) :
    ((boxN N).filter (isPerim N)).length ≤ 24 * N := by
  have hrow : ∀ (i : Nat),
      (((List.range N).flatMap fun (j : Nat) => fin6List.map fun k => ((i : Int), (j : Int), k)).filter (isPerim N)).length ≤
        (if i == 0 || i == N - 1 then 6 * N else 12) := by
    intro i
    by_cases hi : (i == 0 || i == N - 1) = true
    · simp only [hi, ite_true]
      have hle := List.length_filter_le (isPerim N) ((List.range N).flatMap fun (j : Nat) => fin6List.map fun k => ((i : Int), (j : Int), k))
      have hlen : ((List.range N).flatMap fun (j : Nat) => fin6List.map fun k => ((i : Int), (j : Int), k)).length = 6 * N := by
        simp only [List.length_flatMap, List.length_map, fin6List, List.length_cons, List.length_nil]
        rw [sum_map_const, List.length_range]; omega
      omega
    · have hif : (i == 0 || i == N - 1) = false := by
        cases h : (i == 0 || i == N - 1) with
        | false => rfl
        | true => exact absurd h hi
      simp only [hif, Bool.false_eq_true, ite_false]
      simp only [Bool.or_eq_true, beq_iff_eq, not_or] at hi
      have hgen : ∀ (js : List Nat),
          ((js.flatMap fun (j : Nat) => fin6List.map fun k => ((i : Int), (j : Int), k)).filter (isPerim N)).length ≤
            6 * ((js.filter fun j => decide (j == 0)).length + (js.filter fun j => decide (j == N - 1)).length) := by
        intro js
        induction js with
        | nil => simp
        | cons j rest ih =>
          simp only [List.flatMap_cons, List.filter_append, List.length_append, List.filter_cons]
          by_cases hj0 : j = 0
          · subst hj0
            have h6 : ((fin6List.map fun k => ((i : Int), ((0 : Nat) : Int), k)).filter (isPerim N)).length ≤ 6 := by
              have := List.length_filter_le (isPerim N) (fin6List.map fun k => ((i : Int), ((0 : Nat) : Int), k))
              simpa [fin6List] using this
            simp only [beq_self_eq_true, decide_true, ite_true, List.length_cons]
            cases hjN : decide (0 == N - 1)
            · simp only [Bool.false_eq_true, ite_false]; omega
            · simp only [ite_true, List.length_cons]; omega
          · by_cases hjN : j = N - 1
            · subst hjN
              have h6 : ((fin6List.map fun k => ((i : Int), ((N - 1 : Nat) : Int), k)).filter (isPerim N)).length ≤ 6 := by
                have := List.length_filter_le (isPerim N) (fin6List.map fun k => ((i : Int), ((N - 1 : Nat) : Int), k))
                simpa [fin6List] using this
              simp only [beq_self_eq_true, decide_true, ite_true, List.length_cons]
              have h0f : decide (N - 1 == 0) = false := by simp [hj0]
              rw [h0f]; simp only [Bool.false_eq_true, ite_false]; omega
            · have hzero : ((fin6List.map fun k => ((i : Int), (j : Int), k)).filter (isPerim N)).length = 0 := by
                rw [List.length_eq_zero_iff, List.filter_eq_nil_iff]
                intro v hv
                rcases List.mem_map.mp hv with ⟨k, _, rfl⟩
                simp only [isPerim, decide_eq_true_eq, Bool.or_eq_true, beq_iff_eq]
                omega
              have h0f : decide (j == 0) = false := by simp [hj0]
              have hNf : decide (j == N - 1) = false := by simp [hjN]
              rw [hzero, h0f, hNf]; simp only [Bool.false_eq_true, ite_false]; omega
      have h1 := hgen (List.range N)
      have h2 := range_filter_eq_le N 0
      have h3 := range_filter_eq_le N (N - 1)
      omega
  have hsum_rows : ∀ (xs : List Nat),
      ((xs.flatMap fun (i : Nat) => (List.range N).flatMap fun (j : Nat) => fin6List.map fun k => ((i : Int), (j : Int), k)).filter (isPerim N)).length ≤
        6 * N * ((xs.filter fun i => decide (i == 0)).length + (xs.filter fun i => decide (i == N - 1)).length) + 12 * xs.length := by
    intro xs
    induction xs with
    | nil => simp
    | cons i rest ih =>
      simp only [List.flatMap_cons, List.filter_append, List.length_append, List.filter_cons, List.length_cons]
      have hr := hrow i
      let a := (rest.filter fun i => decide (i == 0)).length
      let b := (rest.filter fun i => decide (i == N - 1)).length
      change _ ≤ 6 * N * (a + b) + 12 * rest.length at ih
      by_cases hi0 : i = 0
      · subst hi0
        simp only [beq_self_eq_true, Bool.true_or, ite_true, decide_true, List.length_cons] at hr ⊢
        cases hN : decide (0 == N - 1)
        · simp only [Bool.false_eq_true, ite_false]
          have hstep : 6 * N * ((a + 1) + b) = 6 * N * (a + b) + 6 * N := by
            have : (a + 1) + b = (a + b) + 1 := by omega
            rw [this, Nat.mul_add]; simp
          change _ ≤ 6 * N * ((a + 1) + b) + 12 * (rest.length + 1)
          rw [hstep]; omega
        · simp only [ite_true, List.length_cons]
          have hstep : 6 * N * ((a + 1) + (b + 1)) = 6 * N * (a + b) + 12 * N := by
            have : (a + 1) + (b + 1) = (a + b) + 2 := by omega
            rw [this, Nat.mul_add]; omega
          change _ ≤ 6 * N * ((a + 1) + (b + 1)) + 12 * (rest.length + 1)
          rw [hstep]; omega
      · by_cases hiN : i = N - 1
        · subst hiN
          simp only [beq_self_eq_true, Bool.or_true, ite_true, decide_true, List.length_cons] at hr ⊢
          have h0f : decide (N - 1 == 0) = false := by simp [hi0]
          rw [h0f]; simp only [Bool.false_eq_true, ite_false]
          have hstep : 6 * N * (a + (b + 1)) = 6 * N * (a + b) + 6 * N := by
            have : a + (b + 1) = (a + b) + 1 := by omega
            rw [this, Nat.mul_add]; simp
          change _ ≤ 6 * N * (a + (b + 1)) + 12 * (rest.length + 1)
          rw [hstep]; omega
        · have hf : (i == 0 || i == N - 1) = false := by simp [hi0, hiN]
          rw [hf] at hr; simp only [Bool.false_eq_true, ite_false] at hr
          have h0f : decide (i == 0) = false := by simp [hi0]
          have hNf : decide (i == N - 1) = false := by simp [hiN]
          rw [h0f, hNf]; simp only [Bool.false_eq_true, ite_false]
          change _ ≤ 6 * N * (a + b) + 12 * (rest.length + 1)
          omega
  have hall := hsum_rows (List.range N)
  have h2 := range_filter_eq_le N 0
  have h3 := range_filter_eq_le N (N - 1)
  simp only [List.length_range] at hall
  change ((boxN N).filter (isPerim N)).length ≤ _ at hall
  have hmul2 : 6 * N * (((List.range N).filter fun i => decide (i == 0)).length +
      ((List.range N).filter fun i => decide (i == N - 1)).length) ≤ 12 * N := by
    have hs : ((List.range N).filter fun i => decide (i == 0)).length +
        ((List.range N).filter fun i => decide (i == N - 1)).length ≤ 2 := by omega
    calc 6 * N * (((List.range N).filter fun i => decide (i == 0)).length +
            ((List.range N).filter fun i => decide (i == N - 1)).length)
        ≤ 6 * N * 2 := Nat.mul_le_mul_left (6 * N) hs
      _ = 12 * N := by omega
  omega

private theorem allHalfEdges_cons (a : V3464) (rest : List V3464) :
    allHalfEdges (a :: rest) =
      (a, ⟨0, by omega⟩) :: (a, ⟨1, by omega⟩) :: (a, ⟨2, by omega⟩) :: (a, ⟨3, by omega⟩) :: allHalfEdges rest := rfl

/-- Perimeter bound on boundary half-edges of `boxN N`: at most `96 * N` (4 edges per perimeter vertex). -/
theorem boxN_boundary_le (N : Nat) : (boundaryHalfEdges (boxN N)).length ≤ 96 * N := by
  have h1 : (boundaryHalfEdges (boxN N)).length ≤ ((allHalfEdges (boxN N)).filter fun ve => isPerim N ve.1).length := by
    apply filter_length_le_of_imp
    intro ve hve hbd
    simp only [Bool.not_eq_true', List.contains_eq_mem, decide_eq_false_iff_not] at hbd
    simp only [allHalfEdges, List.mem_flatMap, List.mem_map] at hve
    rcases hve with ⟨v, hv, e, _, rfl⟩
    exact boundary_is_perim N v e hv hbd
  have h2 : ∀ (S : List V3464), ((allHalfEdges S).filter fun ve => isPerim N ve.1).length = 4 * (S.filter (isPerim N)).length := by
    intro S
    induction S with
    | nil => simp [allHalfEdges]
    | cons a rest ih =>
      rw [allHalfEdges_cons]
      simp only [List.filter_cons]
      cases hp : isPerim N a
      · simp only [Bool.false_eq_true, ite_false]; exact ih
      · simp only [ite_true, List.length_cons, ih]; omega
  rw [h2 (boxN N)] at h1
  have h3 := boxN_perim_le N
  omega

/-- MAIN ASYMPTOTIC BOX DENSITY LOWER BOUND ON INFINITE GRID 3.4.6.4 (PURE KERNEL!):
    For EVERY identifying code `C` on 3.4.6.4 and EVERY `N : Nat`,
      132 * N^2 <= 60 * |C cap boxN N| + 2688 * N,
    i.e., |C cap boxN N| / |boxN N| >= 11/30 - 112 / (15 * N) -> 11/30 as N -> infinity! -/
theorem boxN_density_lower_bound (C : V3464 -> Bool) (hC : IsIdentifyingCode C) (N : Nat) :
    132 * (N : Int) * (N : Int) ≤ 60 * (((boxN N).filter C).length : Int) + 2688 * (N : Int) := by
  have hfin := finite_region_density_bound C hC (boxN N) (boxN_nodup N)
  have hlen : ((boxN N).length : Int) = 6 * (N : Int) * (N : Int) := by
    rw [boxN_len]; simp only [Int.natCast_mul]; rfl
  have h22 : (22 : Int) * ((boxN N).length : Int) = 132 * (N : Int) * (N : Int) := by
    rw [hlen]
    have : (22 : Int) * (6 * (N : Int) * (N : Int)) = (22 * 6) * (N : Int) * (N : Int) := by
      rw [← Int.mul_assoc, ← Int.mul_assoc]
    simpa using this
  have hbd : ((boundaryHalfEdges (boxN N)).length : Int) ≤ 96 * (N : Int) := by
    have := boxN_boundary_le N
    omega
  rw [h22] at hfin
  omega

end Archimedean3464
