/-
  EXACT ASYMPTOTIC 12/13 RANDOMIZED FALSE-NAME-PROOF AUCTION THEOREM (`randomized_fnp_12_13.lean`):
  Pure-Init Lean 4.34.0 (0 imports, 0 Mathlib, 0 sorry, 0 warnings, 0 native_decide, standard kernel axioms ONLY).

  ONE shared `structure RandMech` and ONE shared `structure Axioms (M : RandMech)` for BOTH halves of
      lim_{N -> inf} r*_rand(m = 2, V = 3, N) = 12 / 13:
    1. Upper half (`ub_half` & `ub_limit`):
       For EVERY `M : RandMech` satisfying `Axioms M` and EVERY `N >= 3`, there exists a profile `P` with
       `1 <= size P <= N` such that `eff(M, P) <= U(N) = (10 + 24 * 2^(N-3)) / (9 + 26 * 2^(N-3))`;
       consequently, for EVERY rational `eps = epsNum / epsDen > 0`, there exists `N >= 3` such that
       EVERY `M` satisfying `Axioms M` has a profile of size <= N with `eff(M, P) <= 12/13 + eps`.
    2. Lower half (`lb_half`):
       The concrete frozen D = 26 64-state mechanism `mech12_13 : RandMech` (SHA dbcc77f8...) satisfies
       ALL 13 fields of `Axioms mech12_13` AND achieves `13 * W mech12_13 P >= 12 * opt P * mech12_13.D`
       for EVERY non-empty profile `P : Prof` of arbitrary size!
    3. Combined theorem (`pinch_12_13`): states both halves over the exact same `RandMech` and `Axioms`.
-/

set_option maxHeartbeats 4000000

namespace Pinch12_13

abbrev Prof := Nat → Nat → Nat

/-- indicator profile of one copy of type (m0, v0) -/
def ind (m0 v0 : Nat) : Prof := fun m v => if m = m0 ∧ v = v0 then 1 else 0

def grid (m v : Nat) : Prop := 1 ≤ m ∧ m ≤ 3 ∧ 1 ≤ v ∧ v ≤ 3

def size (P : Prof) : Nat :=
  P 1 1 + P 1 2 + P 1 3 + P 2 1 + P 2 2 + P 2 3 + P 3 1 + P 3 2 + P 3 3

def topV (P : Prof) (m : Nat) : Nat :=
  if P m 3 > 0 then 3 else if P m 2 > 0 then 2 else if P m 1 > 0 then 1 else 0

/-- OPT for m=2 single-minded bidders: max(topA + topB, topAB). -/
def opt (P : Prof) : Int :=
  if topV P 1 + topV P 2 ≥ topV P 3 then ((topV P 1 + topV P 2 : Nat) : Int) else ((topV P 3 : Nat) : Int)

/-- value obtained when the reported bundle m' is won by a bidder whose true bundle is m -/
def covv (m' m v : Nat) : Int := if m' = m ∨ m' = 3 then (v : Int) else 0

/-- P' = P - (m,v) + (m',v')  (pointwise, no subtraction) -/
def IsDev1 (P : Prof) (m v m' v' : Nat) (P' : Prof) : Prop :=
  ∀ x y, P' x y + ind m v x y = P x y + ind m' v' x y

/-- P'' = P - (m,v) + (m1,v1) + (m2,v2) -/
def IsDev2 (P : Prof) (m v m1 v1 m2 v2 : Nat) (P'' : Prof) : Prop :=
  ∀ x y, P'' x y + ind m v x y = P x y + ind m1 v1 x y + ind m2 v2 x y

structure RandMech where
  D   : Int
  X   : Prof → Nat → Nat → Int
  Pay : Prof → Nat → Nat → Int
  Y   : Prof → Nat → Nat → Int

def sumV (f : Nat → Int) : Int := f 1 + f 2 + f 3

def W (M : RandMech) (P : Prof) : Int :=
  sumV (fun v => (v : Int) * M.X P 1 v) + sumV (fun v => (v : Int) * M.X P 2 v) +
  sumV (fun v => (v : Int) * M.X P 3 v)

/-- per-copy truthful utility numerator (aggregate over the c copies) -/
def U (M : RandMech) (P : Prof) (m v : Nat) : Int := (v : Int) * M.X P m v - M.Pay P m v

structure Axioms (M : RandMech) : Prop where
  hD    : M.D > 0
  supp  : ∀ P m v, P m v = 0 → M.X P m v = 0 ∧ M.Pay P m v = 0
  ysupp : ∀ P a b, P 1 a = 0 ∨ P 2 b = 0 → M.Y P a b = 0
  xnn   : ∀ P m v, M.X P m v ≥ 0
  ynn   : ∀ P a b, M.Y P a b ≥ 0
  /-- feasibility: Pr[A sold] + Pr[B sold] - Pr[A and B sold to singles] + Pr[AB sold] ≤ 1 -/
  feas  : ∀ P, sumV (M.X P 1) + sumV (M.X P 2) - sumV (fun a => sumV (M.Y P a)) + sumV (M.X P 3) ≤ M.D
  yA    : ∀ P a, sumV (M.Y P a) ≤ M.X P 1 a
  yB    : ∀ P b, sumV (fun a => M.Y P a b) ≤ M.X P 2 b
  npt   : ∀ P m v, M.Pay P m v ≥ 0
  ir    : ∀ P m v, M.Pay P m v ≤ (v : Int) * M.X P m v
  /-- DSIC (one copy of (m,v) reports (m',v'); it then is one of c' copies of (m',v')) -/
  dsic  : ∀ P P' m v m' v', grid m v → grid m' v' → P m v ≥ 1 → IsDev1 P m v m' v' P' →
            (P' m' v' : Int) * U M P m v ≥
            (P m v : Int) * (covv m' m v * M.X P' m' v' - M.Pay P' m' v')
  /-- FNP, 1 -> 2 split into two copies of the SAME type (mutually exclusive winners) -/
  fnpSame : ∀ P P'' m v m1 v1, grid m v → grid m1 v1 → P m v ≥ 1 → IsDev2 P m v m1 v1 m1 v1 P'' →
            (P'' m1 v1 : Int) * U M P m v ≥
            (P m v : Int) * (2 * covv m1 m v * M.X P'' m1 v1 - 2 * M.Pay P'' m1 v1)
  /-- FNP, 1 -> 2 split into two DIFFERENT types; an AB-minded bidder splitting into A:a + B:b
      obtains AB only when both shills win (joint probability Y/(c1 c2)). -/
  fnpDiff : ∀ P P'' m v m1 v1 m2 v2, grid m v → grid m1 v1 → grid m2 v2 → P m v ≥ 1 →
            ¬ (m1 = m2 ∧ v1 = v2) → IsDev2 P m v m1 v1 m2 v2 P'' →
            (P'' m1 v1 : Int) * (P'' m2 v2 : Int) * U M P m v ≥
            (P m v : Int) * ((P'' m2 v2 : Int) * covv m1 m v * M.X P'' m1 v1 +
                             (P'' m1 v1 : Int) * covv m2 m v * M.X P'' m2 v2 +
                             (if m = 3 ∧ m1 = 1 ∧ m2 = 2 then (v : Int) * M.Y P'' v1 v2 else 0) -
                             ((P'' m2 v2 : Int) * M.Pay P'' m1 v1 + (P'' m1 v1 : Int) * M.Pay P'' m2 v2))

-- ============================================================================
-- 1. UPPER HALF: FarkasSpike contraction (unchanged algebra, chain step supplied as a bound)
-- ============================================================================

theorem pow2_pos (m : Nat) : (2 ^ m : Int) > 0 := by
  induction m with
  | zero => decide
  | succ k ih =>
    have h : (2 ^ (k + 1) : Int) = 2 * (2 ^ k : Int) := by
      rw [Int.pow_succ, Int.mul_comm]
    omega

/-- aggregated chain telescoping: if (j+3) s_j ≥ 2 (j+2) s_{j+1} for j < m then (m+2) s_0 ≥ 2^(m+1) s_m -/
theorem chain_agg (s : Nat → Int) :
    ∀ m : Nat, (∀ j : Nat, j < m → ((j : Int) + 3) * s j ≥ 2 * ((j : Int) + 2) * s (j + 1)) →
      ((m : Int) + 2) * s 0 ≥ (2 ^ (m + 1) : Int) * s m
  | 0, _ => by
    have h : (2 ^ (0 + 1) : Int) = 2 := rfl
    rw [h]; simp
  | k + 1, hstep => by
    have hih := chain_agg s k (fun j hj => hstep j (Nat.lt_succ_of_lt hj))
    have hlast := hstep k (Nat.lt_succ_self k)
    have hp : (2 ^ (k + 1) : Int) ≥ 0 := Int.le_of_lt (pow2_pos (k + 1))
    -- (k+2)(k+3) s0 ≥ (k+3) 2^(k+1) s_k ≥ 2^(k+1) 2 (k+2) s_{k+1}
    have h1 : ((k : Int) + 3) * (((k : Int) + 2) * s 0) ≥ ((k : Int) + 3) * ((2 ^ (k + 1) : Int) * s k) :=
      Int.mul_le_mul_of_nonneg_left hih (by omega)
    have h2 : (2 ^ (k + 1) : Int) * (((k : Int) + 3) * s k) ≥
              (2 ^ (k + 1) : Int) * (2 * ((k : Int) + 2) * s (k + 1)) :=
      Int.mul_le_mul_of_nonneg_left hlast hp
    have e1 : ((k : Int) + 3) * ((2 ^ (k + 1) : Int) * s k) = (2 ^ (k + 1) : Int) * (((k : Int) + 3) * s k) := by
      rw [← Int.mul_assoc, Int.mul_comm ((k : Int) + 3), Int.mul_assoc]
    have e2 : (2 ^ (k + 1) : Int) * (2 * ((k : Int) + 2) * s (k + 1)) =
              ((k : Int) + 2) * ((2 ^ (k + 1 + 1) : Int) * s (k + 1)) := by
      rw [Int.pow_succ (2 : Int) (k + 1)]
      simp only [Int.mul_assoc, Int.mul_comm, Int.mul_left_comm]
    have e3 : ((k : Int) + 3) * (((k : Int) + 2) * s 0) = ((k : Int) + 2) * (((k : Int) + 3) * s 0) := by
      simp only [Int.mul_left_comm]
    have h3 : ((k : Int) + 2) * ((2 ^ (k + 1 + 1) : Int) * s (k + 1)) ≤ ((k : Int) + 2) * (((k : Int) + 3) * s 0) := by
      rw [← e2, ← e3]; rw [e1] at h1; exact Int.le_trans h2 h1
    have h4 := Int.le_of_mul_le_mul_left h3 (by omega : (0 : Int) < (k : Int) + 2)
    have hc : ((k + 1 : Nat) : Int) + 2 = (k : Int) + 3 := by omega
    rw [hc]; exact h4

/-- FarkasSpike.universal_farkas_ub_all_N with the pure-AB chain already telescoped into `hch_bound`
    and per-copy ch2 payment replaced by the aggregate `PG2` (= 2 * pG_ch2).  Algebra unchanged. -/
theorem farkas_core
    (N : Nat) (D : Int)
    (qA0 qB0 qAB0 qG0 pA0 : Int) (hqA0 : qA0 ≥ 0) (hsim0 : qA0 + qB0 + qAB0 + qG0 ≤ D)
    (heff0 : (9 + 26 * (2 ^ (N - 3) : Int)) * (1 * qA0 + 3 * qB0 + 4 * qAB0 + 3 * qG0)
             > (10 + 24 * (2 ^ (N - 3) : Int)) * 4 * D)
    (hirA0 : pA0 ≤ 1 * (qA0 + qAB0))
    (qA1 qB1 qAB1 qG1 pA1 : Int) (hqA1 : qA1 ≥ 0) (hsim1 : qA1 + qB1 + qAB1 + qG1 ≤ D)
    (heff1 : (9 + 26 * (2 ^ (N - 3) : Int)) * (2 * qA1 + 3 * qB1 + 5 * qAB1 + 3 * qG1)
             > (10 + 24 * (2 ^ (N - 3) : Int)) * 5 * D)
    (qA2 qB2 qAB2 qG2 pB2 : Int) (hqB2 : qB2 ≥ 0) (hsim2 : qA2 + qB2 + qAB2 + qG2 ≤ D)
    (heff2 : (9 + 26 * (2 ^ (N - 3) : Int)) * (3 * qA2 + 1 * qB2 + 4 * qAB2 + 3 * qG2)
             > (10 + 24 * (2 ^ (N - 3) : Int)) * 4 * D)
    (hirB2 : pB2 ≤ 1 * (qB2 + qAB2))
    (qA3 qB3 qAB3 qG3 pB3 : Int) (hqB3 : qB3 ≥ 0) (hsim3 : qA3 + qB3 + qAB3 + qG3 ≤ D)
    (heff3 : (9 + 26 * (2 ^ (N - 3) : Int)) * (3 * qA3 + 2 * qB3 + 5 * qAB3 + 3 * qG3)
             > (10 + 24 * (2 ^ (N - 3) : Int)) * 5 * D)
    (qA4 qB4 qAB4 qG4 pA4 pB4 : Int) (hqG4 : qG4 ≥ 0) (hsim4 : qA4 + qB4 + qAB4 + qG4 ≤ D)
    (qS5 qG5 pS5 qS7 qG7 pS7 : Int) (hpS5 : pS5 ≥ 0) (hpS7 : pS7 ≥ 0)
    (hsim5 : qS5 + qG5 ≤ D)
    (heff5 : (9 + 26 * (2 ^ (N - 3) : Int)) * (1 * qS5 + 3 * qG5) > (10 + 24 * (2 ^ (N - 3) : Int)) * 3 * D)
    (hsim7 : qS7 + qG7 ≤ D)
    (heff7 : (9 + 26 * (2 ^ (N - 3) : Int)) * (1 * qS7 + 3 * qG7) > (10 + 24 * (2 ^ (N - 3) : Int)) * 3 * D)
    (q2_9 q3_9 p2_9 : Int) (hsim9 : q2_9 + q3_9 ≤ D)
    (heff9 : (9 + 26 * (2 ^ (N - 3) : Int)) * (2 * q2_9 + 3 * q3_9) > (10 + 24 * (2 ^ (N - 3) : Int)) * 3 * D)
    (qG_ch2 PG2 : Int) (hsim_ch2 : qG_ch2 ≤ D)
    (hch_bound : 3 * qG_ch2 - PG2 ≥ 2 * (2 ^ (N - 3) : Int) * (3 * qAB4 - pA4 - pB4))
    (hdsic_A10 : 2 * (qA1 + qAB1) - pA1 ≥ 2 * (qA0 + qAB0) - pA0)
    (hdsic_A41 : 3 * (qA4 + qAB4) - pA4 ≥ 3 * (qA1 + qAB1) - pA1)
    (hdsic_B32 : 2 * (qB3 + qAB3) - pB3 ≥ 2 * (qB2 + qAB2) - pB2)
    (hdsic_B43 : 3 * (qB4 + qAB4) - pB4 ≥ 3 * (qB3 + qAB3) - pB3)
    (hdsic_S59 : 1 * qS5 - pS5 ≥ 1 * q2_9 - p2_9)
    (hdsic_S79 : 1 * qS7 - pS7 ≥ 1 * q2_9 - p2_9)
    (hdsic_9ch2 : 2 * (2 * q2_9 - p2_9) ≥ 2 * qG_ch2 - PG2) :
    False := by
  let t : Int := (2 ^ (N - 3) : Int)
  have ht_pos : t > 0 := pow2_pos (N - 3)
  let rDen : Int := 9 + 26 * t
  let rNum : Int := 10 + 24 * t
  have hrDen_pos : rDen > 0 := by omega
  have hch_bound' : 3 * qG_ch2 - PG2 ≥ 2 * t * (3 * qAB4 - pA4 - pB4) := hch_bound
  have htop_lin :
      (1 * qS5 + 3 * qG5) + (1 * qS7 + 3 * qG7) + 4 * (2 * q2_9 + 3 * q3_9) + 2 * (3 * qG_ch2 - PG2) ≤ 20 * D := by
    omega
  have hbot_lin :
      4 * (1 * qA0 + 3 * qB0 + 4 * qAB0 + 3 * qG0) +
      2 * (2 * qA1 + 3 * qB1 + 5 * qAB1 + 3 * qG1) +
      4 * (3 * qA2 + 1 * qB2 + 4 * qAB2 + 3 * qG2) +
      2 * (3 * qA3 + 2 * qB3 + 5 * qAB3 + 3 * qG3)
      ≤ 48 * D + 4 * (3 * qAB4 - pA4 - pB4) := by
    omega
  have hbot_scaled :
      t * (4 * (1 * qA0 + 3 * qB0 + 4 * qAB0 + 3 * qG0) +
           2 * (2 * qA1 + 3 * qB1 + 5 * qAB1 + 3 * qG1) +
           4 * (3 * qA2 + 1 * qB2 + 4 * qAB2 + 3 * qG2) +
           2 * (3 * qA3 + 2 * qB3 + 5 * qAB3 + 3 * qG3))
      ≤ t * (48 * D + 4 * (3 * qAB4 - pA4 - pB4)) :=
    Int.mul_le_mul_of_nonneg_left hbot_lin (Int.le_of_lt ht_pos)
  have hcancel : t * (48 * D + 4 * (3 * qAB4 - pA4 - pB4)) ≤ 48 * t * D + 2 * (3 * qG_ch2 - PG2) := by
    have hmul : t * (48 * D + 4 * (3 * qAB4 - pA4 - pB4)) =
                48 * t * D + 2 * (2 * t * (3 * qAB4 - pA4 - pB4)) := by
      rw [Int.mul_add]
      have ha : t * (48 * D) = 48 * t * D := by rw [← Int.mul_assoc, Int.mul_comm t 48]
      have hb : t * (4 * (3 * qAB4 - pA4 - pB4)) = 2 * (2 * t * (3 * qAB4 - pA4 - pB4)) := by
        have h4 : (4 : Int) = 2 * 2 := rfl
        rw [h4, ← Int.mul_assoc, ← Int.mul_assoc, Int.mul_comm t 2, Int.mul_assoc 2 t 2, Int.mul_comm t 2, ← Int.mul_assoc 2 2 t]
        rw [Int.mul_assoc 2 2 t, Int.mul_assoc 2 (2 * t)]
      rw [ha, hb]
    omega
  let W_top : Int := (1 * qS5 + 3 * qG5) + (1 * qS7 + 3 * qG7) + 4 * (2 * q2_9 + 3 * q3_9)
  let W_bot : Int :=
    4 * (1 * qA0 + 3 * qB0 + 4 * qAB0 + 3 * qG0) +
    2 * (2 * qA1 + 3 * qB1 + 5 * qAB1 + 3 * qG1) +
    4 * (3 * qA2 + 1 * qB2 + 4 * qAB2 + 3 * qG2) +
    2 * (3 * qA3 + 2 * qB3 + 5 * qAB3 + 3 * qG3)
  have hW_upper : W_top + t * W_bot ≤ (20 + 48 * t) * D := by
    have hsum : W_top + t * W_bot ≤ 20 * D + 48 * t * D := by
      have h1 : t * W_bot ≤ 48 * t * D + 2 * (3 * qG_ch2 - PG2) := Int.le_trans hbot_scaled hcancel
      omega
    have hfac : 20 * D + 48 * t * D = (20 + 48 * t) * D := by
      rw [Int.add_mul]
    omega
  have hW_upper_scaled : rDen * (W_top + t * W_bot) ≤ rDen * ((20 + 48 * t) * D) :=
    Int.mul_le_mul_of_nonneg_left hW_upper (Int.le_of_lt hrDen_pos)
  have heff0' : rDen * (1 * qA0 + 3 * qB0 + 4 * qAB0 + 3 * qG0) > rNum * 4 * D := heff0
  have heff1' : rDen * (2 * qA1 + 3 * qB1 + 5 * qAB1 + 3 * qG1) > rNum * 5 * D := heff1
  have heff2' : rDen * (3 * qA2 + 1 * qB2 + 4 * qAB2 + 3 * qG2) > rNum * 4 * D := heff2
  have heff3' : rDen * (3 * qA3 + 2 * qB3 + 5 * qAB3 + 3 * qG3) > rNum * 5 * D := heff3
  have heff5' : rDen * (1 * qS5 + 3 * qG5) > rNum * 3 * D := heff5
  have heff7' : rDen * (1 * qS7 + 3 * qG7) > rNum * 3 * D := heff7
  have heff9' : rDen * (2 * q2_9 + 3 * q3_9) > rNum * 3 * D := heff9
  have heff_top : rDen * W_top > rNum * 18 * D := by
    have h1 : rDen * W_top =
        rDen * (1 * qS5 + 3 * qG5) + rDen * (1 * qS7 + 3 * qG7) + 4 * (rDen * (2 * q2_9 + 3 * q3_9)) := by
      dsimp only [W_top]
      rw [Int.mul_add, Int.mul_add, ← Int.mul_assoc rDen 4, Int.mul_comm rDen 4, Int.mul_assoc 4 rDen]
    have h2 : rNum * 18 * D = rNum * 3 * D + rNum * 3 * D + 4 * (rNum * 3 * D) := by
      have h18 : (18 : Int) = 3 + 3 + 4 * 3 := rfl
      rw [h18, Int.mul_add, Int.mul_add, Int.add_mul, Int.add_mul]
      have a4 : rNum * (4 * 3) * D = 4 * (rNum * 3 * D) := by
        rw [← Int.mul_assoc rNum 4 3, Int.mul_comm rNum 4, Int.mul_assoc 4 rNum 3, Int.mul_assoc 4 (rNum * 3) D]
      rw [a4]
    rw [h1, h2]
    omega
  have heff_bot : rDen * W_bot > rNum * 52 * D := by
    have h1 : rDen * W_bot =
        4 * (rDen * (1 * qA0 + 3 * qB0 + 4 * qAB0 + 3 * qG0)) +
        2 * (rDen * (2 * qA1 + 3 * qB1 + 5 * qAB1 + 3 * qG1)) +
        4 * (rDen * (3 * qA2 + 1 * qB2 + 4 * qAB2 + 3 * qG2)) +
        2 * (rDen * (3 * qA3 + 2 * qB3 + 5 * qAB3 + 3 * qG3)) := by
      dsimp only [W_bot]
      rw [Int.mul_add, Int.mul_add, Int.mul_add]
      have c4a : rDen * (4 * (1 * qA0 + 3 * qB0 + 4 * qAB0 + 3 * qG0)) = 4 * (rDen * (1 * qA0 + 3 * qB0 + 4 * qAB0 + 3 * qG0)) := by
        rw [← Int.mul_assoc, Int.mul_comm rDen 4, Int.mul_assoc]
      have c2a : rDen * (2 * (2 * qA1 + 3 * qB1 + 5 * qAB1 + 3 * qG1)) = 2 * (rDen * (2 * qA1 + 3 * qB1 + 5 * qAB1 + 3 * qG1)) := by
        rw [← Int.mul_assoc, Int.mul_comm rDen 2, Int.mul_assoc]
      have c4b : rDen * (4 * (3 * qA2 + 1 * qB2 + 4 * qAB2 + 3 * qG2)) = 4 * (rDen * (3 * qA2 + 1 * qB2 + 4 * qAB2 + 3 * qG2)) := by
        rw [← Int.mul_assoc, Int.mul_comm rDen 4, Int.mul_assoc]
      have c2b : rDen * (2 * (3 * qA3 + 2 * qB3 + 5 * qAB3 + 3 * qG3)) = 2 * (rDen * (3 * qA3 + 2 * qB3 + 5 * qAB3 + 3 * qG3)) := by
        rw [← Int.mul_assoc, Int.mul_comm rDen 2, Int.mul_assoc]
      rw [c4a, c2a, c4b, c2b]
    have h2 : rNum * 52 * D = 4 * (rNum * 4 * D) + 2 * (rNum * 5 * D) + 4 * (rNum * 4 * D) + 2 * (rNum * 5 * D) := by
      have h52 : (52 : Int) = 4 * 4 + 2 * 5 + 4 * 4 + 2 * 5 := rfl
      rw [h52, Int.mul_add, Int.mul_add, Int.mul_add, Int.add_mul, Int.add_mul, Int.add_mul]
      have a1 : rNum * (4 * 4) * D = 4 * (rNum * 4 * D) := by
        rw [← Int.mul_assoc rNum 4 4, Int.mul_comm (rNum * 4) 4, Int.mul_assoc 4 (rNum * 4) D]
      have a2 : rNum * (2 * 5) * D = 2 * (rNum * 5 * D) := by
        rw [← Int.mul_assoc rNum 2 5, Int.mul_comm rNum 2, Int.mul_assoc 2 rNum 5, Int.mul_assoc 2 (rNum * 5) D]
      rw [a1, a2]
    rw [h1, h2]
    omega
  have heff_bot_t : t * (rDen * W_bot) > t * (rNum * 52 * D) :=
    Int.mul_lt_mul_of_pos_left heff_bot ht_pos
  have hLHS_eq : rDen * (W_top + t * W_bot) = rDen * W_top + t * (rDen * W_bot) := by
    rw [Int.mul_add, ← Int.mul_assoc rDen t, Int.mul_comm rDen t, Int.mul_assoc t rDen]
  have hRHS_eq : rNum * 18 * D + t * (rNum * 52 * D) = rDen * ((20 + 48 * t) * D) := by
    have h1 : t * (rNum * 52 * D) = rNum * (52 * t) * D := by
      rw [← Int.mul_assoc t (rNum * 52), ← Int.mul_assoc t rNum 52, Int.mul_comm t rNum, Int.mul_assoc rNum t 52, Int.mul_comm t 52]
    have h2 : rNum * 18 * D + rNum * (52 * t) * D = rNum * (18 + 52 * t) * D := by
      rw [← Int.add_mul, ← Int.mul_add]
    have h3 : (18 + 52 * t : Int) = 2 * rDen := by dsimp only [rDen]; omega
    have h4 : (20 + 48 * t : Int) = 2 * rNum := by dsimp only [rNum]; omega
    rw [h1, h2, h3, h4]
    rw [← Int.mul_assoc rNum 2 rDen, Int.mul_comm rNum 2, Int.mul_assoc 2 rNum rDen, Int.mul_comm rNum rDen, ← Int.mul_assoc 2 rDen rNum, Int.mul_comm 2 rDen, Int.mul_assoc rDen 2 rNum, Int.mul_assoc rDen (2 * rNum) D]
  omega

-- ---------------------------------------------------------------------------
-- Core profiles of the (N+8)-profile family as SHARED-CLASS profiles
-- ---------------------------------------------------------------------------

/-- (A:a, B:b, AB:3 × k) -/
def pAB (a b k : Nat) : Prof := fun x y => ind 1 a x y + ind 2 b x y + k * ind 3 3 x y
/-- (S:s, AB:3) with S = mask ms -/
def pS (ms s : Nat) : Prof := fun x y => ind ms s x y + ind 3 3 x y
/-- (AB:2, AB:3) -/
def p9 : Prof := fun x y => ind 3 2 x y + ind 3 3 x y
/-- (AB:3 × (j+2)) -/
def pCh (j : Nat) : Prof := fun x y => (j + 2) * ind 3 3 x y

/-- eff(P) ≤ U(N) in cross-multiplied form -/
def EffLeU (M : RandMech) (N : Nat) (P : Prof) : Prop :=
  (9 + 26 * (2 ^ (N - 3) : Int)) * W M P ≤ (10 + 24 * (2 ^ (N - 3) : Int)) * opt P * M.D

theorem not_lt_iff_le' {a b : Int} : ¬ (a > b) ↔ a ≤ b := Int.not_lt

macro "indsimp" : tactic => `(tactic| (simp only [ind, pAB, pS, p9, pCh]; repeat' split) <;> omega)

-- ============================================================================
-- 1B. COMPLETION OF UPPER HALF (`ub_half` & `ub_limit`) — ZERO SORRY
-- ============================================================================

theorem sumV_eq_of_zero {f : Nat → Int} (v : Nat)
    (h1 : v ≠ 1 → f 1 = 0) (h2 : v ≠ 2 → f 2 = 0) (h3 : v ≠ 3 → f 3 = 0)
    (hv : 1 ≤ v ∧ v ≤ 3) : sumV f = f v := by
  unfold sumV
  rcases hv with ⟨hlo, hhi⟩
  have hcase : v = 1 ∨ v = 2 ∨ v = 3 := by omega
  rcases hcase with rfl | rfl | rfl
  · rw [h2 (by omega), h3 (by omega)]; omega
  · rw [h1 (by omega), h3 (by omega)]; omega
  · rw [h1 (by omega), h2 (by omega)]; omega

theorem sumV_zero {f : Nat → Int} (h1 : f 1 = 0) (h2 : f 2 = 0) (h3 : f 3 = 0) :
    sumV f = 0 := by
  unfold sumV; omega

theorem pow2_ge_succ (m : Nat) : 2 ^ m ≥ m + 1 := by
  induction m with
  | zero => decide
  | succ k ih =>
    have h : 2 ^ (k + 1) = 2 * 2 ^ k := by rw [Nat.pow_succ, Nat.mul_comm]
    omega

theorem ub_half (M : RandMech) (hM : Axioms M) (N : Nat) (hN : N ≥ 3) :
    ∃ P : Prof, 2 ≤ size P ∧ size P ≤ N ∧ EffLeU M N P := by
  let k := N - 2
  have hk : k ≥ 1 := by omega
  refine Classical.byContradiction (fun hne => ?_)
  have hall : ∀ P, 2 ≤ size P → size P ≤ N → ¬ EffLeU M N P := by
    intro P h1 h2 hP; exact hne ⟨P, h1, h2, hP⟩
  have heff : ∀ P, 2 ≤ size P → size P ≤ N →
      (9 + 26 * (2 ^ (N - 3) : Int)) * W M P > (10 + 24 * (2 ^ (N - 3) : Int)) * opt P * M.D := by
    intro P h1 h2; have := hall P h1 h2; unfold EffLeU at this; exact Int.lt_of_not_ge this
  have z : ∀ P m v, P m v = 0 → M.X P m v = 0 := fun P m v h => (hM.supp P m v h).1
  have zy : ∀ P a b, P 1 a = 0 ∨ P 2 b = 0 → M.Y P a b = 0 := hM.ysupp
  -- Generic facts for P = pAB a b k with a,b in {1,2,3}
  have pAB_size : ∀ a b, 1 ≤ a → a ≤ 3 → 1 ≤ b → b ≤ 3 → size (pAB a b k) = N := by
    intro a b ha1 ha3 hb1 hb3
    simp only [size, pAB, ind]
    have ha : a = 1 ∨ a = 2 ∨ a = 3 := by omega
    have hb : b = 1 ∨ b = 2 ∨ b = 3 := by omega
    rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl <;> simp <;> omega
  have pAB_opt : ∀ a b, 1 ≤ a → a ≤ 3 → 1 ≤ b → b ≤ 3 → a + b ≥ 3 → opt (pAB a b k) = ((a + b : Nat) : Int) := by
    intro a b ha1 ha3 hb1 hb3 hab
    have h1 : topV (pAB a b k) 1 = a := by
      have ha : a = 1 ∨ a = 2 ∨ a = 3 := by omega
      rcases ha with rfl | rfl | rfl <;> (unfold topV pAB ind; simp)
    have h2 : topV (pAB a b k) 2 = b := by
      have hb : b = 1 ∨ b = 2 ∨ b = 3 := by omega
      rcases hb with rfl | rfl | rfl <;> (unfold topV pAB ind; simp)
    have h3 : topV (pAB a b k) 3 = 3 := by
      unfold topV pAB ind; simp [show k > 0 by omega]
    unfold opt; rw [h1, h2, h3]; split <;> omega
  have pAB_sums : ∀ a b, 1 ≤ a → a ≤ 3 → 1 ≤ b → b ≤ 3 →
      M.X (pAB a b k) 1 a - M.Y (pAB a b k) a b ≥ 0 ∧
      M.X (pAB a b k) 2 b - M.Y (pAB a b k) a b ≥ 0 ∧
      M.X (pAB a b k) 3 3 ≥ 0 ∧
      (M.X (pAB a b k) 1 a - M.Y (pAB a b k) a b) +
        (M.X (pAB a b k) 2 b - M.Y (pAB a b k) a b) +
        M.Y (pAB a b k) a b + M.X (pAB a b k) 3 3 ≤ M.D ∧
      W M (pAB a b k) =
        (a : Int) * (M.X (pAB a b k) 1 a - M.Y (pAB a b k) a b) +
        (b : Int) * (M.X (pAB a b k) 2 b - M.Y (pAB a b k) a b) +
        ((a + b : Nat) : Int) * M.Y (pAB a b k) a b +
        3 * M.X (pAB a b k) 3 3 := by
    intro a b ha1 ha3 hb1 hb3
    have hP1 : ∀ v, v ≠ a → pAB a b k 1 v = 0 := by intro v hv; simp only [pAB, ind]; split <;> split <;> split <;> omega
    have hP2 : ∀ v, v ≠ b → pAB a b k 2 v = 0 := by intro v hv; simp only [pAB, ind]; split <;> split <;> split <;> omega
    have hP3 : ∀ v, v ≠ 3 → pAB a b k 3 v = 0 := by intro v hv; simp only [pAB, ind]; split <;> split <;> split <;> omega
    have hsX1 : sumV (M.X (pAB a b k) 1) = M.X (pAB a b k) 1 a := sumV_eq_of_zero a (fun h => z _ 1 1 (hP1 1 (Ne.symm h))) (fun h => z _ 1 2 (hP1 2 (Ne.symm h))) (fun h => z _ 1 3 (hP1 3 (Ne.symm h))) ⟨ha1, ha3⟩
    have hsX2 : sumV (M.X (pAB a b k) 2) = M.X (pAB a b k) 2 b := sumV_eq_of_zero b (fun h => z _ 2 1 (hP2 1 (Ne.symm h))) (fun h => z _ 2 2 (hP2 2 (Ne.symm h))) (fun h => z _ 2 3 (hP2 3 (Ne.symm h))) ⟨hb1, hb3⟩
    have hsX3 : sumV (M.X (pAB a b k) 3) = M.X (pAB a b k) 3 3 := sumV_eq_of_zero 3 (fun h => z _ 3 1 (hP3 1 (by omega))) (fun h => z _ 3 2 (hP3 2 (by omega))) (fun h => z _ 3 3 (hP3 3 (by omega))) ⟨by omega, by omega⟩
    have hsYa : sumV (M.Y (pAB a b k) a) = M.Y (pAB a b k) a b := sumV_eq_of_zero b (fun h => zy _ a 1 (Or.inr (hP2 1 (Ne.symm h)))) (fun h => zy _ a 2 (Or.inr (hP2 2 (Ne.symm h)))) (fun h => zy _ a 3 (Or.inr (hP2 3 (Ne.symm h)))) ⟨hb1, hb3⟩
    have hsYb : sumV (fun x => M.Y (pAB a b k) x b) = M.Y (pAB a b k) a b := sumV_eq_of_zero a (fun h => zy _ 1 b (Or.inl (hP1 1 (Ne.symm h)))) (fun h => zy _ 2 b (Or.inl (hP1 2 (Ne.symm h)))) (fun h => zy _ 3 b (Or.inl (hP1 3 (Ne.symm h)))) ⟨ha1, ha3⟩
    have hsY : sumV (fun x => sumV (M.Y (pAB a b k) x)) = M.Y (pAB a b k) a b := by
      have hrow : ∀ x, x ≠ a → sumV (M.Y (pAB a b k) x) = 0 := fun x hx =>
        sumV_zero (zy _ x 1 (Or.inl (hP1 x hx))) (zy _ x 2 (Or.inl (hP1 x hx))) (zy _ x 3 (Or.inl (hP1 x hx)))
      rw [sumV_eq_of_zero a (fun h => hrow 1 (Ne.symm h)) (fun h => hrow 2 (Ne.symm h)) (fun h => hrow 3 (Ne.symm h)) ⟨ha1, ha3⟩, hsYa]
    have hyA := hM.yA (pAB a b k) a; rw [hsYa] at hyA
    have hyB := hM.yB (pAB a b k) b; rw [hsYb] at hyB
    have hfeas := hM.feas (pAB a b k); rw [hsX1, hsX2, hsX3, hsY] at hfeas
    have hW1 : sumV (fun v => (v : Int) * M.X (pAB a b k) 1 v) = (a : Int) * M.X (pAB a b k) 1 a :=
      sumV_eq_of_zero a (fun h => by rw [z _ 1 1 (hP1 1 (Ne.symm h))]; omega) (fun h => by rw [z _ 1 2 (hP1 2 (Ne.symm h))]; omega) (fun h => by rw [z _ 1 3 (hP1 3 (Ne.symm h))]; omega) ⟨ha1, ha3⟩
    have hW2 : sumV (fun v => (v : Int) * M.X (pAB a b k) 2 v) = (b : Int) * M.X (pAB a b k) 2 b :=
      sumV_eq_of_zero b (fun h => by rw [z _ 2 1 (hP2 1 (Ne.symm h))]; omega) (fun h => by rw [z _ 2 2 (hP2 2 (Ne.symm h))]; omega) (fun h => by rw [z _ 2 3 (hP2 3 (Ne.symm h))]; omega) ⟨hb1, hb3⟩
    have hW3 : sumV (fun v => (v : Int) * M.X (pAB a b k) 3 v) = 3 * M.X (pAB a b k) 3 3 :=
      sumV_eq_of_zero 3 (fun h => by rw [z _ 3 1 (hP3 1 (by omega))]; omega) (fun h => by rw [z _ 3 2 (hP3 2 (by omega))]; omega) (fun h => by rw [z _ 3 3 (hP3 3 (by omega))]; omega) ⟨by omega, by omega⟩
    have hW : W M (pAB a b k) = (a : Int) * (M.X (pAB a b k) 1 a - M.Y (pAB a b k) a b) + (b : Int) * (M.X (pAB a b k) 2 b - M.Y (pAB a b k) a b) + ((a + b : Nat) : Int) * M.Y (pAB a b k) a b + 3 * M.X (pAB a b k) 3 3 := by
      unfold W; rw [hW1, hW2, hW3]
      have ha_e : (a : Int) * (M.X (pAB a b k) 1 a - M.Y (pAB a b k) a b) = (a : Int) * M.X (pAB a b k) 1 a - (a : Int) * M.Y (pAB a b k) a b := Int.mul_sub _ _ _
      have hb_e : (b : Int) * (M.X (pAB a b k) 2 b - M.Y (pAB a b k) a b) = (b : Int) * M.X (pAB a b k) 2 b - (b : Int) * M.Y (pAB a b k) a b := Int.mul_sub _ _ _
      have hab_e : ((a + b : Nat) : Int) * M.Y (pAB a b k) a b = (a : Int) * M.Y (pAB a b k) a b + (b : Int) * M.Y (pAB a b k) a b := by
        have hcast : ((a + b : Nat) : Int) = (a : Int) + (b : Int) := Int.natCast_add a b
        rw [hcast, Int.add_mul]
      omega
    exact ⟨by omega, by omega, hM.xnn (pAB a b k) 3 3, by omega, hW⟩

  -- Instantiate the 5 bottom profiles P0..P4
  have h0 := pAB_sums 1 3 (by omega) (by omega) (by omega) (by omega)
  have h1 := pAB_sums 2 3 (by omega) (by omega) (by omega) (by omega)
  have h2 := pAB_sums 3 1 (by omega) (by omega) (by omega) (by omega)
  have h3 := pAB_sums 3 2 (by omega) (by omega) (by omega) (by omega)
  have h4 := pAB_sums 3 3 (by omega) (by omega) (by omega) (by omega)
  let qAB0 := M.Y (pAB 1 3 k) 1 3; let qA0 := M.X (pAB 1 3 k) 1 1 - qAB0; let qB0 := M.X (pAB 1 3 k) 2 3 - qAB0; let qG0 := M.X (pAB 1 3 k) 3 3; let pA0 := M.Pay (pAB 1 3 k) 1 1
  let qAB1 := M.Y (pAB 2 3 k) 2 3; let qA1 := M.X (pAB 2 3 k) 1 2 - qAB1; let qB1 := M.X (pAB 2 3 k) 2 3 - qAB1; let qG1 := M.X (pAB 2 3 k) 3 3; let pA1 := M.Pay (pAB 2 3 k) 1 2
  let qAB2 := M.Y (pAB 3 1 k) 3 1; let qA2 := M.X (pAB 3 1 k) 1 3 - qAB2; let qB2 := M.X (pAB 3 1 k) 2 1 - qAB2; let qG2 := M.X (pAB 3 1 k) 3 3; let pB2 := M.Pay (pAB 3 1 k) 2 1
  let qAB3 := M.Y (pAB 3 2 k) 3 2; let qA3 := M.X (pAB 3 2 k) 1 3 - qAB3; let qB3 := M.X (pAB 3 2 k) 2 2 - qAB3; let qG3 := M.X (pAB 3 2 k) 3 3; let pB3 := M.Pay (pAB 3 2 k) 2 2
  let qAB4 := M.Y (pAB 3 3 k) 3 3; let qA4 := M.X (pAB 3 3 k) 1 3 - qAB4; let qB4 := M.X (pAB 3 3 k) 2 3 - qAB4; let qG4 := M.X (pAB 3 3 k) 3 3; let pA4 := M.Pay (pAB 3 3 k) 1 3; let pB4 := M.Pay (pAB 3 3 k) 2 3

  have heff0 : (9 + 26 * (2 ^ (N - 3) : Int)) * (1 * qA0 + 3 * qB0 + 4 * qAB0 + 3 * qG0) > (10 + 24 * (2 ^ (N - 3) : Int)) * 4 * M.D := by
    have hs := pAB_size 1 3 (by omega) (by omega) (by omega) (by omega)
    have ho := pAB_opt 1 3 (by omega) (by omega) (by omega) (by omega) (by omega)
    have h := heff (pAB 1 3 k) (by omega) (by omega)
    rw [h0.2.2.2.2, ho] at h; exact h
  have heff1 : (9 + 26 * (2 ^ (N - 3) : Int)) * (2 * qA1 + 3 * qB1 + 5 * qAB1 + 3 * qG1) > (10 + 24 * (2 ^ (N - 3) : Int)) * 5 * M.D := by
    have hs := pAB_size 2 3 (by omega) (by omega) (by omega) (by omega)
    have ho := pAB_opt 2 3 (by omega) (by omega) (by omega) (by omega) (by omega)
    have h := heff (pAB 2 3 k) (by omega) (by omega)
    rw [h1.2.2.2.2, ho] at h; exact h
  have heff2 : (9 + 26 * (2 ^ (N - 3) : Int)) * (3 * qA2 + 1 * qB2 + 4 * qAB2 + 3 * qG2) > (10 + 24 * (2 ^ (N - 3) : Int)) * 4 * M.D := by
    have hs := pAB_size 3 1 (by omega) (by omega) (by omega) (by omega)
    have ho := pAB_opt 3 1 (by omega) (by omega) (by omega) (by omega) (by omega)
    have h := heff (pAB 3 1 k) (by omega) (by omega)
    rw [h2.2.2.2.2, ho] at h; exact h
  have heff3 : (9 + 26 * (2 ^ (N - 3) : Int)) * (3 * qA3 + 2 * qB3 + 5 * qAB3 + 3 * qG3) > (10 + 24 * (2 ^ (N - 3) : Int)) * 5 * M.D := by
    have hs := pAB_size 3 2 (by omega) (by omega) (by omega) (by omega)
    have ho := pAB_opt 3 2 (by omega) (by omega) (by omega) (by omega) (by omega)
    have h := heff (pAB 3 2 k) (by omega) (by omega)
    rw [h3.2.2.2.2, ho] at h; exact h
  have hirA0 : pA0 ≤ 1 * (qA0 + qAB0) := by have h := hM.ir (pAB 1 3 k) 1 1; dsimp only [pA0, qA0, qAB0]; omega
  have hirB2 : pB2 ≤ 1 * (qB2 + qAB2) := by have h := hM.ir (pAB 3 1 k) 2 1; dsimp only [pB2, qB2, qAB2]; omega

  -- Profile 5: (A:1, AB:3)
  let qS5 := M.X (pS 1 1) 1 1; let qG5 := M.X (pS 1 1) 3 3; let pS5 := M.Pay (pS 1 1) 1 1
  have hsim5 : qS5 + qG5 ≤ M.D := by
    have hf := hM.feas (pS 1 1)
    have hX1 : sumV (M.X (pS 1 1) 1) = qS5 := by
      unfold sumV; rw [z (pS 1 1) 1 2 (by decide), z (pS 1 1) 1 3 (by decide)]; dsimp only [qS5]; omega
    have hX2 : sumV (M.X (pS 1 1) 2) = 0 := sumV_zero (z _ 2 1 (by decide)) (z _ 2 2 (by decide)) (z _ 2 3 (by decide))
    have hX3 : sumV (M.X (pS 1 1) 3) = qG5 := by
      unfold sumV; rw [z (pS 1 1) 3 1 (by decide), z (pS 1 1) 3 2 (by decide)]; dsimp only [qG5]; omega
    have hY : sumV (fun x => sumV (M.Y (pS 1 1) x)) = 0 :=
      sumV_zero (sumV_zero (zy _ 1 1 (Or.inr (by decide))) (zy _ 1 2 (Or.inr (by decide))) (zy _ 1 3 (Or.inr (by decide))))
                (sumV_zero (zy _ 2 1 (Or.inr (by decide))) (zy _ 2 2 (Or.inr (by decide))) (zy _ 2 3 (Or.inr (by decide))))
                (sumV_zero (zy _ 3 1 (Or.inr (by decide))) (zy _ 3 2 (Or.inr (by decide))) (zy _ 3 3 (Or.inr (by decide))))
    rw [hX1, hX2, hX3, hY] at hf; omega
  have heff5 : (9 + 26 * (2 ^ (N - 3) : Int)) * (1 * qS5 + 3 * qG5) > (10 + 24 * (2 ^ (N - 3) : Int)) * 3 * M.D := by
    have hsz : size (pS 1 1) = 2 := by decide
    have h := heff (pS 1 1) (by omega) (by omega)
    have ho : opt (pS 1 1) = 3 := by decide
    have hW : W M (pS 1 1) = 1 * qS5 + 3 * qG5 := by
      unfold W sumV; dsimp only
      rw [z (pS 1 1) 1 2 (by decide), z (pS 1 1) 1 3 (by decide),
          z (pS 1 1) 2 1 (by decide), z (pS 1 1) 2 2 (by decide), z (pS 1 1) 2 3 (by decide),
          z (pS 1 1) 3 1 (by decide), z (pS 1 1) 3 2 (by decide)]
      dsimp only [qS5, qG5]; omega
    rw [hW, ho] at h; exact h

  -- Profile 7: (B:1, AB:3)
  let qS7 := M.X (pS 2 1) 2 1; let qG7 := M.X (pS 2 1) 3 3; let pS7 := M.Pay (pS 2 1) 2 1
  have hsim7 : qS7 + qG7 ≤ M.D := by
    have hf := hM.feas (pS 2 1)
    have hX1 : sumV (M.X (pS 2 1) 1) = 0 := sumV_zero (z _ 1 1 (by decide)) (z _ 1 2 (by decide)) (z _ 1 3 (by decide))
    have hX2 : sumV (M.X (pS 2 1) 2) = qS7 := by
      unfold sumV; rw [z (pS 2 1) 2 2 (by decide), z (pS 2 1) 2 3 (by decide)]; dsimp only [qS7]; omega
    have hX3 : sumV (M.X (pS 2 1) 3) = qG7 := by
      unfold sumV; rw [z (pS 2 1) 3 1 (by decide), z (pS 2 1) 3 2 (by decide)]; dsimp only [qG7]; omega
    have hY : sumV (fun x => sumV (M.Y (pS 2 1) x)) = 0 :=
      sumV_zero (sumV_zero (zy _ 1 1 (Or.inl (by decide))) (zy _ 1 2 (Or.inl (by decide))) (zy _ 1 3 (Or.inl (by decide))))
                (sumV_zero (zy _ 2 1 (Or.inl (by decide))) (zy _ 2 2 (Or.inl (by decide))) (zy _ 2 3 (Or.inl (by decide))))
                (sumV_zero (zy _ 3 1 (Or.inl (by decide))) (zy _ 3 2 (Or.inl (by decide))) (zy _ 3 3 (Or.inl (by decide))))
    rw [hX1, hX2, hX3, hY] at hf; omega
  have heff7 : (9 + 26 * (2 ^ (N - 3) : Int)) * (1 * qS7 + 3 * qG7) > (10 + 24 * (2 ^ (N - 3) : Int)) * 3 * M.D := by
    have hsz : size (pS 2 1) = 2 := by decide
    have h := heff (pS 2 1) (by omega) (by omega)
    have ho : opt (pS 2 1) = 3 := by decide
    have hW : W M (pS 2 1) = 1 * qS7 + 3 * qG7 := by
      unfold W sumV; dsimp only
      rw [z (pS 2 1) 1 1 (by decide), z (pS 2 1) 1 2 (by decide), z (pS 2 1) 1 3 (by decide),
          z (pS 2 1) 2 2 (by decide), z (pS 2 1) 2 3 (by decide),
          z (pS 2 1) 3 1 (by decide), z (pS 2 1) 3 2 (by decide)]
      dsimp only [qS7, qG7]; omega
    rw [hW, ho] at h; exact h

  -- Profile 9: (AB:2, AB:3)
  let q2_9 := M.X p9 3 2; let q3_9 := M.X p9 3 3; let p2_9 := M.Pay p9 3 2
  have hsim9 : q2_9 + q3_9 ≤ M.D := by
    have hf := hM.feas p9
    have hX1 : sumV (M.X p9 1) = 0 := sumV_zero (z _ 1 1 (by decide)) (z _ 1 2 (by decide)) (z _ 1 3 (by decide))
    have hX2 : sumV (M.X p9 2) = 0 := sumV_zero (z _ 2 1 (by decide)) (z _ 2 2 (by decide)) (z _ 2 3 (by decide))
    have hX3 : sumV (M.X p9 3) = q2_9 + q3_9 := by unfold sumV; rw [z _ 3 1 (by decide)]; omega
    have hY : sumV (fun x => sumV (M.Y p9 x)) = 0 :=
      sumV_zero (sumV_zero (zy _ 1 1 (Or.inl (by decide))) (zy _ 1 2 (Or.inl (by decide))) (zy _ 1 3 (Or.inl (by decide))))
                (sumV_zero (zy _ 2 1 (Or.inl (by decide))) (zy _ 2 2 (Or.inl (by decide))) (zy _ 2 3 (Or.inl (by decide))))
                (sumV_zero (zy _ 3 1 (Or.inl (by decide))) (zy _ 3 2 (Or.inl (by decide))) (zy _ 3 3 (Or.inl (by decide))))
    rw [hX1, hX2, hX3, hY] at hf; omega
  have heff9 : (9 + 26 * (2 ^ (N - 3) : Int)) * (2 * q2_9 + 3 * q3_9) > (10 + 24 * (2 ^ (N - 3) : Int)) * 3 * M.D := by
    have hsz : size p9 = 2 := by decide
    have h := heff p9 (by omega) (by omega)
    have ho : opt p9 = 3 := by decide
    have hW : W M p9 = 2 * q2_9 + 3 * q3_9 := by
      unfold W sumV; dsimp only
      rw [z p9 1 1 (by decide), z p9 1 2 (by decide), z p9 1 3 (by decide),
          z p9 2 1 (by decide), z p9 2 2 (by decide), z p9 2 3 (by decide),
          z p9 3 1 (by decide)]
      dsimp only [q2_9, q3_9]; omega
    rw [hW, ho] at h; exact h

  -- Pure-AB chain pCh 0 .. pCh (N-3)
  let qG_ch2 := M.X (pCh 0) 3 3; let PG2 := M.Pay (pCh 0) 3 3
  have hsim_ch2 : qG_ch2 ≤ M.D := by
    have hf := hM.feas (pCh 0)
    have hX1 : sumV (M.X (pCh 0) 1) = 0 := sumV_zero (z _ 1 1 (by decide)) (z _ 1 2 (by decide)) (z _ 1 3 (by decide))
    have hX2 : sumV (M.X (pCh 0) 2) = 0 := sumV_zero (z _ 2 1 (by decide)) (z _ 2 2 (by decide)) (z _ 2 3 (by decide))
    have hX3 : sumV (M.X (pCh 0) 3) = qG_ch2 := by
      unfold sumV; rw [z (pCh 0) 3 1 (by decide), z (pCh 0) 3 2 (by decide)]; dsimp only [qG_ch2]; omega
    have hY : sumV (fun x => sumV (M.Y (pCh 0) x)) = 0 :=
      sumV_zero (sumV_zero (zy _ 1 1 (Or.inl (by decide))) (zy _ 1 2 (Or.inl (by decide))) (zy _ 1 3 (Or.inl (by decide))))
                (sumV_zero (zy _ 2 1 (Or.inl (by decide))) (zy _ 2 2 (Or.inl (by decide))) (zy _ 2 3 (Or.inl (by decide))))
                (sumV_zero (zy _ 3 1 (Or.inl (by decide))) (zy _ 3 2 (Or.inl (by decide))) (zy _ 3 3 (Or.inl (by decide))))
    rw [hX1, hX2, hX3, hY] at hf; omega

  -- Chain telescoping via fnpSame + bottom split via fnpDiff
  let s : Nat → Int := fun j => U M (pCh j) 3 3
  have hchain : ∀ j : Nat, j < N - 3 → ((j : Int) + 3) * s j ≥ 2 * ((j : Int) + 2) * s (j + 1) := by
    intro j _
    have hdev : IsDev2 (pCh j) 3 3 3 3 3 3 (pCh (j + 1)) := by
      intro x y; indsimp
    have hfn := hM.fnpSame (pCh j) (pCh (j + 1)) 3 3 3 3 (by unfold grid; omega) (by unfold grid; omega)
      (by simp [pCh, ind]) hdev
    have hc1 : (pCh j 3 3 : Int) = (j : Int) + 2 := by simp [pCh, ind]
    have hc2 : (pCh (j + 1) 3 3 : Int) = (j : Int) + 3 := by simp [pCh, ind]; omega
    have hcov : covv 3 3 3 = 3 := by decide
    rw [hc1, hc2, hcov] at hfn
    dsimp only [s, U] at hfn ⊢
    have h2 : 2 * 3 * M.X (pCh (j + 1)) 3 3 - 2 * M.Pay (pCh (j + 1)) 3 3 =
              2 * (3 * M.X (pCh (j + 1)) 3 3 - M.Pay (pCh (j + 1)) 3 3) := by omega
    rw [h2] at hfn
    have h3 : ((j : Int) + 2) * (2 * (3 * M.X (pCh (j + 1)) 3 3 - M.Pay (pCh (j + 1)) 3 3)) =
              2 * ((j : Int) + 2) * (3 * M.X (pCh (j + 1)) 3 3 - M.Pay (pCh (j + 1)) 3 3) := by
      rw [← Int.mul_assoc, Int.mul_comm ((j : Int) + 2) 2]
    rw [h3] at hfn; exact hfn
  have hagg := chain_agg s (N - 3) hchain
  have hbot_dev : IsDev2 (pCh (N - 3)) 3 3 1 3 2 3 (pAB 3 3 k) := by
    intro x y; dsimp only [k]; indsimp
  have hbot_fn := hM.fnpDiff (pCh (N - 3)) (pAB 3 3 k) 3 3 1 3 2 3
    (by unfold grid; omega) (by unfold grid; omega) (by unfold grid; omega)
    (by simp [pCh, ind]) (by omega) hbot_dev
  have hc_ch : (pCh (N - 3) 3 3 : Int) = ((N - 3 : Nat) : Int) + 2 := by simp [pCh, ind]
  have hc_a4 : (pAB 3 3 k 1 3 : Int) = 1 := by simp [pAB, ind]
  have hc_b4 : (pAB 3 3 k 2 3 : Int) = 1 := by simp [pAB, ind]
  have hcv1 : covv 1 3 3 = 0 := by decide
  have hcv2 : covv 2 3 3 = 0 := by decide
  rw [hc_ch, hc_a4, hc_b4, hcv1, hcv2] at hbot_fn
  simp only [Int.one_mul, Int.zero_mul, Int.zero_add, Int.add_zero, and_self, ↓reduceIte] at hbot_fn
  have hch_bound : 3 * qG_ch2 - PG2 ≥ 2 * (2 ^ (N - 3) : Int) * (3 * qAB4 - pA4 - pB4) := by
    have hpos_pow : (2 ^ (N - 3 + 1) : Int) ≥ 0 := Int.le_of_lt (pow2_pos (N - 3 + 1))
    have hm1 := Int.mul_le_mul_of_nonneg_left hbot_fn hpos_pow
    have htr : (2 ^ (N - 3 + 1) : Int) * ((((N - 3 : Nat) : Int) + 2) * (3 * qAB4 - (pA4 + pB4))) ≤
               (((N - 3 : Nat) : Int) + 2) * s 0 := Int.le_trans hm1 hagg
    have hcomm : (2 ^ (N - 3 + 1) : Int) * ((((N - 3 : Nat) : Int) + 2) * (3 * qAB4 - (pA4 + pB4))) =
                 (((N - 3 : Nat) : Int) + 2) * ((2 ^ (N - 3 + 1) : Int) * (3 * qAB4 - (pA4 + pB4))) := by
      simp only [Int.mul_left_comm]
    rw [hcomm] at htr
    have hcan := Int.le_of_mul_le_mul_left htr (by omega : (0 : Int) < ((N - 3 : Nat) : Int) + 2)
    have hpow2 : (2 ^ (N - 3 + 1) : Int) = 2 * (2 ^ (N - 3) : Int) := by
      rw [Int.pow_succ, Int.mul_comm]
    have hs0 : s 0 = 3 * qG_ch2 - PG2 := rfl
    have hsub : 3 * qAB4 - (pA4 + pB4) = 3 * qAB4 - pA4 - pB4 := by omega
    rw [hpow2, hs0, hsub] at hcan
    exact hcan

  -- 7 DSIC inequalities directly from hM.dsic
  have hdsic_A10 : 2 * (qA1 + qAB1) - pA1 ≥ 2 * (qA0 + qAB0) - pA0 := by
    have hd := hM.dsic (pAB 2 3 k) (pAB 1 3 k) 1 2 1 1 (by unfold grid; omega) (by unfold grid; omega)
      (by simp [pAB, ind]) (by intro x y; indsimp)
    have h1 : pAB 2 3 k 1 2 = 1 := by simp [pAB, ind]
    have h2 : pAB 1 3 k 1 1 = 1 := by simp [pAB, ind]
    have h3 : covv 1 1 2 = 2 := by decide
    rw [h1, h2, h3] at hd; dsimp only [U, qA1, qAB1, pA1, qA0, qAB0, pA0] at hd ⊢; omega
  have hdsic_A41 : 3 * (qA4 + qAB4) - pA4 ≥ 3 * (qA1 + qAB1) - pA1 := by
    have hd := hM.dsic (pAB 3 3 k) (pAB 2 3 k) 1 3 1 2 (by unfold grid; omega) (by unfold grid; omega)
      (by simp [pAB, ind]) (by intro x y; indsimp)
    have h1 : pAB 3 3 k 1 3 = 1 := by simp [pAB, ind]
    have h2 : pAB 2 3 k 1 2 = 1 := by simp [pAB, ind]
    have h3 : covv 1 1 3 = 3 := by decide
    rw [h1, h2, h3] at hd; dsimp only [U, qA4, qAB4, pA4, qA1, qAB1, pA1] at hd ⊢; omega
  have hdsic_B32 : 2 * (qB3 + qAB3) - pB3 ≥ 2 * (qB2 + qAB2) - pB2 := by
    have hd := hM.dsic (pAB 3 2 k) (pAB 3 1 k) 2 2 2 1 (by unfold grid; omega) (by unfold grid; omega)
      (by simp [pAB, ind]) (by intro x y; indsimp)
    have h1 : pAB 3 2 k 2 2 = 1 := by simp [pAB, ind]
    have h2 : pAB 3 1 k 2 1 = 1 := by simp [pAB, ind]
    have h3 : covv 2 2 2 = 2 := by decide
    rw [h1, h2, h3] at hd; dsimp only [U, qB3, qAB3, pB3, qB2, qAB2, pB2] at hd ⊢; omega
  have hdsic_B43 : 3 * (qB4 + qAB4) - pB4 ≥ 3 * (qB3 + qAB3) - pB3 := by
    have hd := hM.dsic (pAB 3 3 k) (pAB 3 2 k) 2 3 2 2 (by unfold grid; omega) (by unfold grid; omega)
      (by simp [pAB, ind]) (by intro x y; indsimp)
    have h1 : pAB 3 3 k 2 3 = 1 := by simp [pAB, ind]
    have h2 : pAB 3 2 k 2 2 = 1 := by simp [pAB, ind]
    have h3 : covv 2 2 3 = 3 := by decide
    rw [h1, h2, h3] at hd; dsimp only [U, qB4, qAB4, pB4, qB3, qAB3, pB3] at hd ⊢; omega
  have hdsic_S59 : 1 * qS5 - pS5 ≥ 1 * q2_9 - p2_9 := by
    have hd := hM.dsic (pS 1 1) p9 1 1 3 2 (by unfold grid; omega) (by unfold grid; omega)
      (by decide) (by intro x y; indsimp)
    have h1 : pS 1 1 1 1 = 1 := by decide
    have h2 : p9 3 2 = 1 := by decide
    have h3 : covv 3 1 1 = 1 := by decide
    rw [h1, h2, h3] at hd; dsimp only [U, qS5, pS5, q2_9, p2_9] at hd ⊢; omega
  have hdsic_S79 : 1 * qS7 - pS7 ≥ 1 * q2_9 - p2_9 := by
    have hd := hM.dsic (pS 2 1) p9 2 1 3 2 (by unfold grid; omega) (by unfold grid; omega)
      (by decide) (by intro x y; indsimp)
    have h1 : pS 2 1 2 1 = 1 := by decide
    have h2 : p9 3 2 = 1 := by decide
    have h3 : covv 3 2 1 = 1 := by decide
    rw [h1, h2, h3] at hd; dsimp only [U, qS7, pS7, q2_9, p2_9] at hd ⊢; omega
  have hdsic_9ch2 : 2 * (2 * q2_9 - p2_9) ≥ 2 * qG_ch2 - PG2 := by
    have hd := hM.dsic p9 (pCh 0) 3 2 3 3 (by unfold grid; omega) (by unfold grid; omega)
      (by decide) (by intro x y; indsimp)
    have h1 : p9 3 2 = 1 := by decide
    have h2 : pCh 0 3 3 = 2 := by decide
    have h3 : covv 3 3 2 = 2 := by decide
    rw [h1, h2, h3] at hd; dsimp only [U, q2_9, p2_9, qG_ch2, PG2] at hd ⊢; omega

  exact farkas_core N M.D
    qA0 qB0 qAB0 qG0 pA0 h0.1 h0.2.2.2.1 heff0 hirA0
    qA1 qB1 qAB1 qG1 pA1 h1.1 h1.2.2.2.1 heff1
    qA2 qB2 qAB2 qG2 pB2 h2.2.1 h2.2.2.2.1 heff2 hirB2
    qA3 qB3 qAB3 qG3 pB3 h3.2.1 h3.2.2.2.1 heff3
    qA4 qB4 qAB4 qG4 pA4 pB4 h4.2.2.1 h4.2.2.2.1
    qS5 qG5 pS5 qS7 qG7 pS7 (hM.npt _ _ _) (hM.npt _ _ _) hsim5 heff5 hsim7 heff7
    q2_9 q3_9 p2_9 hsim9 heff9
    qG_ch2 PG2 hsim_ch2 hch_bound
    hdsic_A10 hdsic_A41 hdsic_B32 hdsic_B43 hdsic_S59 hdsic_S79 hdsic_9ch2

/-- Epsilon-delta asymptotic upper bound over the shared `RandMech` / `Axioms` class:
    for EVERY rational eps = epsNum/epsDen > 0, there exists N >= 3 such that EVERY mechanism
    satisfying `Axioms M` has a profile of size <= N with eff(M, P) <= 12/13 + epsNum/epsDen. -/
theorem ub_limit (epsNum epsDen : Int) (heNum : epsNum > 0) (heDen : epsDen > 0) :
    ∃ N : Nat, N ≥ 3 ∧ ∀ M : RandMech, Axioms M →
      ∃ P : Prof, 2 ≤ size P ∧ size P ≤ N ∧
        (13 * epsDen) * W M P ≤ (12 * epsDen + 13 * epsNum) * opt P * M.D := by
  let N := 3 + epsDen.toNat
  refine ⟨N, by omega, fun M hM => ?_⟩
  rcases ub_half M hM N (by omega) with ⟨P, h1, h2, hU⟩
  refine ⟨P, h1, h2, ?_⟩
  unfold EffLeU at hU
  let t : Int := (2 ^ (N - 3) : Int)
  have ht_ge : t ≥ epsDen + 1 := by
    have hnat : 2 ^ (N - 3) ≥ (N - 3) + 1 := pow2_ge_succ (N - 3)
    have hcast : ((2 ^ (N - 3) : Nat) : Int) = t := by
      dsimp only [t]; exact Int.natCast_pow 2 (N - 3)
    omega
  have ht_pos : t > 0 := by omega
  have hrDen_pos : (9 + 26 * t : Int) > 0 := by omega
  have hopt_nn : opt P ≥ 0 := by unfold opt; split <;> omega
  have hOD_nn : opt P * M.D ≥ 0 := Int.mul_nonneg hopt_nn (Int.le_of_lt hM.hD)
  -- (10 + 24t) * (13 * epsDen) <= (9 + 26t) * (12 * epsDen + 13 * epsNum)
  -- Diff = (9 + 26t)*13*epsNum - 22*epsDen >= 26*t*13 - 22*epsDen > 0 since epsNum >= 1 and t > epsDen!
  have hfrac : (13 * epsDen) * (10 + 24 * t) ≤ (9 + 26 * t) * (12 * epsDen + 13 * epsNum) := by
    have hmul : (9 + 26 * t) * (13 * epsNum) ≥ (9 + 26 * t) * 13 := by
      have : 13 * epsNum ≥ 13 := by omega
      exact Int.mul_le_mul_of_nonneg_left this (by omega)
    have hlin : (13 * epsDen) * (10 + 24 * t) - (9 + 26 * t) * (12 * epsDen) = 22 * epsDen := by
      have h1 : (13 * epsDen) * (10 + 24 * t) = 130 * epsDen + 312 * (epsDen * t) := by
        rw [Int.mul_add]
        have a : (13 * epsDen) * 10 = 130 * epsDen := by rw [Int.mul_comm (13 * epsDen) 10, ← Int.mul_assoc]; rfl
        have b : (13 * epsDen) * (24 * t) = 312 * (epsDen * t) := by
          rw [← Int.mul_assoc, Int.mul_assoc 13 epsDen 24, Int.mul_comm epsDen 24, ← Int.mul_assoc 13 24 epsDen, Int.mul_assoc]
          rfl
        rw [a, b]
      have h2 : (9 + 26 * t) * (12 * epsDen) = 108 * epsDen + 312 * (epsDen * t) := by
        rw [Int.add_mul]
        have a : 9 * (12 * epsDen) = 108 * epsDen := by rw [← Int.mul_assoc]; rfl
        have b : (26 * t) * (12 * epsDen) = 312 * (epsDen * t) := by
          rw [Int.mul_comm (26 * t), ← Int.mul_assoc, Int.mul_assoc 12 epsDen 26, Int.mul_comm epsDen 26, ← Int.mul_assoc 12 26 epsDen, Int.mul_assoc]
          rfl
        rw [a, b]
      omega
    have h2 : (9 + 26 * t) * (12 * epsDen + 13 * epsNum) =
              (9 + 26 * t) * (12 * epsDen) + (9 + 26 * t) * (13 * epsNum) := Int.mul_add _ _ _
    omega
  -- Scale hU by (13 * epsDen) > 0 and hfrac by opt P * M.D >= 0, then cancel (9 + 26t) > 0!
  have h1s := Int.mul_le_mul_of_nonneg_left hU (by omega : (0 : Int) ≤ 13 * epsDen)
  have h2s := Int.mul_le_mul_of_nonneg_right hfrac hOD_nn
  have heqL : (13 * epsDen) * ((9 + 26 * t) * W M P) = (9 + 26 * t) * ((13 * epsDen) * W M P) := by
    simp only [Int.mul_assoc, Int.mul_comm, Int.mul_left_comm]
  have heqM : (13 * epsDen) * ((10 + 24 * t) * opt P * M.D) =
              ((13 * epsDen) * (10 + 24 * t)) * (opt P * M.D) := by
    simp only [Int.mul_assoc]
  have heqR : ((9 + 26 * t) * (12 * epsDen + 13 * epsNum)) * (opt P * M.D) =
              (9 + 26 * t) * ((12 * epsDen + 13 * epsNum) * opt P * M.D) := by
    simp only [Int.mul_assoc]
  rw [heqL, heqM] at h1s
  rw [heqR] at h2s
  exact Int.le_of_mul_le_mul_left (Int.le_trans h1s h2s) hrDen_pos


-- ============================================================================
-- 2. VERBATIM D = 26 MECHANISM TABLES & CORNER CERTIFICATES (SHA dbcc77f8...)
-- ============================================================================

def D : Int := 26

-- ============================================================================
-- 1. EXACT D = 26 MECHANISM TABLES (RAW FROM SHA dbcc77f82e44ac01...)
-- ============================================================================

def qa_i (a b g : Nat) : Int :=
  match a, b, g with
  | 1, 0, 0 => 24
  | 1, 0, 1 => 24
  | 1, 1, 2 => 2
  | 1, 2, 2 => 2
  | 1, 3, 0 => 2
  | 1, 3, 2 => 2
  | 2, 0, 0 => 24
  | 2, 0, 1 => 24
  | 2, 0, 2 => 4
  | 2, 1, 2 => 2
  | 2, 2, 1 => 2
  | 2, 2, 2 => 2
  | 2, 3, 1 => 2
  | 2, 3, 2 => 2
  | 3, 0, 0 => 24
  | 3, 0, 1 => 24
  | 3, 0, 2 => 24
  | 3, 1, 0 => 2
  | 3, 1, 2 => 2
  | 3, 2, 1 => 2
  | 3, 2, 2 => 2
  | 3, 3, 0 => 2
  | 3, 3, 1 => 2
  | 3, 3, 2 => 2
  | _, _, _ => 0

def qb_i (a b g : Nat) : Int :=
  match a, b, g with
  | 0, 1, 0 => 24
  | 0, 1, 1 => 24
  | 0, 2, 0 => 24
  | 0, 2, 1 => 24
  | 0, 2, 2 => 4
  | 0, 3, 0 => 24
  | 0, 3, 1 => 24
  | 0, 3, 2 => 24
  | 1, 1, 2 => 2
  | 1, 2, 2 => 2
  | 1, 3, 0 => 2
  | 1, 3, 2 => 2
  | 2, 1, 2 => 2
  | 2, 2, 1 => 2
  | 2, 2, 2 => 2
  | 2, 3, 1 => 2
  | 2, 3, 2 => 2
  | 3, 1, 0 => 2
  | 3, 1, 2 => 2
  | 3, 2, 1 => 2
  | 3, 2, 2 => 2
  | 3, 3, 0 => 2
  | 3, 3, 1 => 2
  | 3, 3, 2 => 2
  | _, _, _ => 0

def qab_i (a b g : Nat) : Int :=
  match a, b, g with
  | 1, 1, 0 => 24
  | 1, 1, 1 => 24
  | 1, 1, 2 => 2
  | 1, 2, 0 => 24
  | 1, 2, 1 => 24
  | 1, 2, 2 => 22
  | 1, 3, 0 => 22
  | 1, 3, 1 => 24
  | 1, 3, 2 => 22
  | 1, 3, 3 => 18
  | 2, 1, 0 => 24
  | 2, 1, 1 => 24
  | 2, 1, 2 => 22
  | 2, 2, 0 => 24
  | 2, 2, 1 => 22
  | 2, 2, 2 => 22
  | 2, 2, 3 => 18
  | 2, 3, 0 => 24
  | 2, 3, 1 => 22
  | 2, 3, 2 => 22
  | 2, 3, 3 => 21
  | 3, 1, 0 => 22
  | 3, 1, 1 => 24
  | 3, 1, 2 => 22
  | 3, 1, 3 => 18
  | 3, 2, 0 => 24
  | 3, 2, 1 => 22
  | 3, 2, 2 => 22
  | 3, 2, 3 => 21
  | 3, 3, 0 => 22
  | 3, 3, 1 => 22
  | 3, 3, 2 => 22
  | 3, 3, 3 => 26
  | _, _, _ => 0

def qg_i (a b g : Nat) : Int :=
  match a, b, g with
  | 0, 0, 1 => 24
  | 0, 0, 2 => 24
  | 0, 0, 3 => 26
  | 0, 1, 2 => 24
  | 0, 1, 3 => 26
  | 0, 2, 2 => 20
  | 0, 2, 3 => 24
  | 0, 3, 3 => 24
  | 1, 0, 2 => 24
  | 1, 0, 3 => 26
  | 1, 1, 2 => 20
  | 1, 1, 3 => 24
  | 1, 2, 3 => 24
  | 1, 3, 3 => 8
  | 2, 0, 2 => 20
  | 2, 0, 3 => 24
  | 2, 1, 3 => 24
  | 2, 2, 3 => 8
  | 2, 3, 3 => 5
  | 3, 0, 3 => 24
  | 3, 1, 3 => 8
  | 3, 2, 3 => 5
  | _, _, _ => 0

def pa_i (x y z w : Nat) : Int :=
  match x, y, z, w with
  | 1, 0, 0, 1 => 22
  | 1, 0, 1, 1 => 13
  | 1, 0, 1, 2 => 2
  | 1, 0, 2, 1 => 11
  | 1, 0, 2, 2 => 22
  | 1, 0, 3, 1 => 11
  | 1, 0, 3, 2 => 22
  | 1, 0, 3, 3 => 18
  | 2, 0, 0, 1 => 22
  | 2, 0, 0, 2 => 4
  | 2, 0, 1, 1 => 13
  | 2, 0, 1, 2 => 22
  | 2, 0, 2, 1 => 11
  | 2, 0, 2, 2 => 22
  | 2, 0, 2, 3 => 30
  | 2, 0, 3, 1 => 11
  | 2, 0, 3, 2 => 22
  | 2, 0, 3, 3 => 24
  | 2, 1, 0, 0 => 24
  | 2, 1, 0, 1 => 24
  | 2, 1, 0, 2 => 6
  | 2, 1, 1, 0 => 24
  | 2, 1, 1, 1 => 24
  | 2, 1, 1, 2 => 44
  | 2, 1, 2, 0 => 24
  | 2, 1, 2, 1 => 24
  | 2, 1, 2, 2 => 24
  | 2, 1, 2, 3 => 30
  | 2, 1, 3, 0 => 24
  | 2, 1, 3, 1 => 24
  | 2, 1, 3, 2 => 24
  | 2, 1, 3, 3 => 24
  | 3, 0, 0, 1 => 22
  | 3, 0, 0, 2 => 44
  | 3, 0, 1, 1 => 13
  | 3, 0, 1, 2 => 22
  | 3, 0, 1, 3 => 36
  | 3, 0, 2, 1 => 11
  | 3, 0, 2, 2 => 22
  | 3, 0, 2, 3 => 39
  | 3, 0, 3, 1 => 11
  | 3, 0, 3, 2 => 22
  | 3, 0, 3, 3 => 39
  | 3, 1, 0, 0 => 24
  | 3, 1, 0, 1 => 24
  | 3, 1, 0, 2 => 46
  | 3, 1, 1, 0 => 24
  | 3, 1, 1, 1 => 24
  | 3, 1, 1, 2 => 44
  | 3, 1, 1, 3 => 36
  | 3, 1, 2, 0 => 24
  | 3, 1, 2, 1 => 24
  | 3, 1, 2, 2 => 24
  | 3, 1, 2, 3 => 39
  | 3, 1, 3, 0 => 24
  | 3, 1, 3, 1 => 24
  | 3, 1, 3, 2 => 24
  | 3, 1, 3, 3 => 39
  | 3, 2, 0, 0 => 48
  | 3, 2, 0, 1 => 48
  | 3, 2, 0, 2 => 48
  | 3, 2, 1, 0 => 48
  | 3, 2, 1, 1 => 48
  | 3, 2, 1, 2 => 48
  | 3, 2, 1, 3 => 36
  | 3, 2, 2, 0 => 48
  | 3, 2, 2, 1 => 48
  | 3, 2, 2, 2 => 48
  | 3, 2, 2, 3 => 42
  | 3, 2, 3, 0 => 48
  | 3, 2, 3, 1 => 48
  | 3, 2, 3, 2 => 48
  | 3, 2, 3, 3 => 54
  | _, _, _, _ => 0

def pb_i (x y z w : Nat) : Int :=
  match x, y, z, w with
  | 1, 0, 0, 1 => 22
  | 1, 1, 0, 1 => 13
  | 1, 1, 0, 2 => 2
  | 1, 2, 0, 1 => 11
  | 1, 2, 0, 2 => 22
  | 1, 3, 0, 1 => 11
  | 1, 3, 0, 2 => 22
  | 1, 3, 0, 3 => 18
  | 2, 0, 0, 1 => 22
  | 2, 0, 0, 2 => 4
  | 2, 0, 1, 0 => 24
  | 2, 0, 1, 1 => 24
  | 2, 0, 1, 2 => 6
  | 2, 1, 0, 1 => 13
  | 2, 1, 0, 2 => 22
  | 2, 1, 1, 0 => 24
  | 2, 1, 1, 1 => 24
  | 2, 1, 1, 2 => 44
  | 2, 2, 0, 1 => 11
  | 2, 2, 0, 2 => 22
  | 2, 2, 0, 3 => 30
  | 2, 2, 1, 0 => 24
  | 2, 2, 1, 1 => 24
  | 2, 2, 1, 2 => 24
  | 2, 2, 1, 3 => 30
  | 2, 3, 0, 1 => 11
  | 2, 3, 0, 2 => 22
  | 2, 3, 0, 3 => 24
  | 2, 3, 1, 0 => 24
  | 2, 3, 1, 1 => 24
  | 2, 3, 1, 2 => 24
  | 2, 3, 1, 3 => 24
  | 3, 0, 0, 1 => 22
  | 3, 0, 0, 2 => 44
  | 3, 0, 1, 0 => 24
  | 3, 0, 1, 1 => 24
  | 3, 0, 1, 2 => 46
  | 3, 0, 2, 0 => 48
  | 3, 0, 2, 1 => 48
  | 3, 0, 2, 2 => 48
  | 3, 1, 0, 1 => 13
  | 3, 1, 0, 2 => 22
  | 3, 1, 0, 3 => 36
  | 3, 1, 1, 0 => 24
  | 3, 1, 1, 1 => 24
  | 3, 1, 1, 2 => 44
  | 3, 1, 1, 3 => 36
  | 3, 1, 2, 0 => 48
  | 3, 1, 2, 1 => 48
  | 3, 1, 2, 2 => 48
  | 3, 1, 2, 3 => 36
  | 3, 2, 0, 1 => 11
  | 3, 2, 0, 2 => 22
  | 3, 2, 0, 3 => 39
  | 3, 2, 1, 0 => 24
  | 3, 2, 1, 1 => 24
  | 3, 2, 1, 2 => 24
  | 3, 2, 1, 3 => 39
  | 3, 2, 2, 0 => 48
  | 3, 2, 2, 1 => 48
  | 3, 2, 2, 2 => 48
  | 3, 2, 2, 3 => 42
  | 3, 3, 0, 1 => 11
  | 3, 3, 0, 2 => 22
  | 3, 3, 0, 3 => 39
  | 3, 3, 1, 0 => 24
  | 3, 3, 1, 1 => 24
  | 3, 3, 1, 2 => 24
  | 3, 3, 1, 3 => 39
  | 3, 3, 2, 0 => 48
  | 3, 3, 2, 1 => 48
  | 3, 3, 2, 2 => 48
  | 3, 3, 2, 3 => 54
  | _, _, _, _ => 0

def pg_i (x y z w : Nat) : Int :=
  match x, y, z, w with
  | 2, 0, 0, 1 => 24
  | 2, 0, 1, 0 => 24
  | 2, 0, 1, 1 => 24
  | 2, 0, 2, 0 => 40
  | 2, 0, 2, 1 => 40
  | 2, 1, 0, 0 => 24
  | 2, 1, 0, 1 => 24
  | 2, 1, 1, 0 => 40
  | 2, 1, 1, 1 => 40
  | 2, 2, 0, 0 => 40
  | 2, 2, 0, 1 => 40
  | 3, 0, 0, 0 => 6
  | 3, 0, 0, 1 => 30
  | 3, 0, 0, 2 => 52
  | 3, 0, 1, 0 => 30
  | 3, 0, 1, 1 => 30
  | 3, 0, 1, 2 => 52
  | 3, 0, 2, 0 => 48
  | 3, 0, 2, 1 => 48
  | 3, 0, 2, 2 => 48
  | 3, 0, 3, 0 => 72
  | 3, 0, 3, 1 => 72
  | 3, 0, 3, 2 => 72
  | 3, 1, 0, 0 => 30
  | 3, 1, 0, 1 => 30
  | 3, 1, 0, 2 => 52
  | 3, 1, 1, 0 => 48
  | 3, 1, 1, 1 => 48
  | 3, 1, 1, 2 => 48
  | 3, 1, 2, 0 => 48
  | 3, 1, 2, 1 => 48
  | 3, 1, 2, 2 => 48
  | 3, 1, 3, 0 => 24
  | 3, 1, 3, 1 => 24
  | 3, 1, 3, 2 => 24
  | 3, 2, 0, 0 => 48
  | 3, 2, 0, 1 => 48
  | 3, 2, 0, 2 => 48
  | 3, 2, 1, 0 => 48
  | 3, 2, 1, 1 => 48
  | 3, 2, 1, 2 => 48
  | 3, 2, 2, 0 => 18
  | 3, 2, 2, 1 => 18
  | 3, 2, 2, 2 => 18
  | 3, 2, 3, 0 => 15
  | 3, 2, 3, 1 => 15
  | 3, 2, 3, 2 => 15
  | 3, 3, 0, 0 => 72
  | 3, 3, 0, 1 => 72
  | 3, 3, 0, 2 => 72
  | 3, 3, 1, 0 => 24
  | 3, 3, 1, 1 => 24
  | 3, 3, 1, 2 => 24
  | 3, 3, 2, 0 => 15
  | 3, 3, 2, 1 => 15
  | 3, 3, 2, 2 => 15
  | _, _, _, _ => 0

-- ============================================================================
-- 2. PART I: UNIVERSAL FEASIBILITY, EFF >= 12/13, NPT, AND IR FOR ALL n >= 1
-- ============================================================================

def optM2 (a1 b1 g1 : Nat) : Int :=
  if a1 + b1 ≥ g1 then (a1 + b1 : Int) else (g1 : Int)

def wfM2 (a1 b1 g1 : Nat) : Int :=
  (a1 : Int) * qa_i a1 b1 g1 +
  (b1 : Int) * qb_i a1 b1 g1 +
  ((a1 + b1 : Nat) : Int) * qab_i a1 b1 g1 +
  (g1 : Int) * qg_i a1 b1 g1

def checkStateLocal (a1 b1 g1 : Nat) : Bool :=
  let qa := qa_i a1 b1 g1
  let qb := qb_i a1 b1 g1
  let qab := qab_i a1 b1 g1
  let qg := qg_i a1 b1 g1
  let feas := (qa ≥ 0) && (qb ≥ 0) && (qab ≥ 0) && (qg ≥ 0) && (qa + qb + qab + qg ≤ D)
  let opt := optM2 a1 b1 g1
  let effOk := (opt == 0) || (13 * wfM2 a1 b1 g1 ≥ 12 * opt * D)
  feas && effOk

def checkAll64Local : Bool :=
  (List.range 4).all fun a1 =>
    (List.range 4).all fun b1 =>
      (List.range 4).all fun g1 =>
        checkStateLocal a1 b1 g1

theorem universal_feas_and_eff_12_13 : checkAll64Local = true := by
  decide

def checkAll256NptIr : Bool :=
  (List.range 4).all fun a1 =>
    (List.range 4).all fun b1 =>
      (List.range 4).all fun g1 =>
        let qA := qa_i a1 b1 g1 + qab_i a1 b1 g1
        let qB := qb_i a1 b1 g1 + qab_i a1 b1 g1
        let qG := qg_i a1 b1 g1
        let okA := (List.range (a1 + 1)).all fun a2 =>
          (a1 == 0) || (let p := pa_i a1 a2 b1 g1; p ≥ 0 && p ≤ (a1 : Int) * qA)
        let okB := (List.range (b1 + 1)).all fun b2 =>
          (b1 == 0) || (let p := pb_i b1 a1 b2 g1; p ≥ 0 && p ≤ (b1 : Int) * qB)
        let okG := (List.range (g1 + 1)).all fun g2 =>
          (g1 == 0) || (let p := pg_i g1 a1 b1 g2; p ≥ 0 && p ≤ (g1 : Int) * qG)
        okA && okB && okG

theorem universal_npt_and_ir : checkAll256NptIr = true := by
  decide

-- Exact witness that 12/13 is attained tightly at (a1=1, b1=0, g1=0):
theorem tight_12_13_witness : 13 * wfM2 1 0 0 = 12 * optM2 1 0 0 * D := by
  decide

-- ============================================================================
-- 3. PART II: EXACT MULTILINEAR HYPERCUBE CORNER THEOREM (ALL n >= 1, ALL s >= 1)
-- ============================================================================

theorem conv_comb_le (a b U m d : Int) (hm0 : 0 ≤ m) (hmd : m ≤ d) (ha : a ≤ U) (hb : b ≤ U) :
    (d - m) * a + m * b ≤ d * U := by
  have h1 : (d - m) * a ≤ (d - m) * U := Int.mul_le_mul_of_nonneg_left ha (by omega)
  have h2 : m * b ≤ m * U := Int.mul_le_mul_of_nonneg_left hb hm0
  have h3 : (d - m) * U + m * U = d * U := by rw [Int.sub_mul]; omega
  omega

/-- Exact algebraic multilinear convex-combination identity on [0, 1]^3 cleared by dA*dB*dG:
    For ANY integer coefficients (c0, cA, cB, cG, cAB) and ANY integers
    0 <= mA <= dA, 0 <= mB <= dB, 0 <= mG <= dG, if all 8 corners (eA, eB, eG) in {0,1}^3
    satisfy f(eA, eB, eG) <= U, then the cleared multilinear evaluation satisfies
      dA*dB*dG*c0 + mA*dB*dG*cA + dA*mB*dG*cB + dA*dB*mG*cG + mA*mB*dG*cAB <= dA*dB*dG*U.
    Proved purely in Init (0 Mathlib)! -/
theorem multilinear_cube_le_of_corners
    (c0 cA cB cG cAB U mA dA mB dB mG dG : Int)
    (hmA0 : 0 ≤ mA) (hmAd : mA ≤ dA)
    (hmB0 : 0 ≤ mB) (hmBd : mB ≤ dB)
    (hmG0 : 0 ≤ mG) (hmGd : mG ≤ dG)
    (h000 : c0 ≤ U)
    (h001 : c0 + cG ≤ U)
    (h010 : c0 + cB ≤ U)
    (h011 : c0 + cB + cG ≤ U)
    (h100 : c0 + cA ≤ U)
    (h101 : c0 + cA + cG ≤ U)
    (h110 : c0 + cA + cB + cAB ≤ U)
    (h111 : c0 + cA + cB + cG + cAB ≤ U) :
    dA * dB * dG * c0 + mA * dB * dG * cA + dA * mB * dG * cB +
    dA * dB * mG * cG + mA * mB * dG * cAB ≤ dA * dB * dG * U := by
  have g00 := conv_comb_le c0 (c0 + cG) U mG dG hmG0 hmGd h000 h001
  have g01 := conv_comb_le (c0 + cB) (c0 + cB + cG) U mG dG hmG0 hmGd h010 h011
  have g10 := conv_comb_le (c0 + cA) (c0 + cA + cG) U mG dG hmG0 hmGd h100 h101
  have g11 := conv_comb_le (c0 + cA + cB + cAB) (c0 + cA + cB + cG + cAB) U mG dG hmG0 hmGd h110 h111
  have b0 := conv_comb_le _ _ (dG * U) mB dB hmB0 hmBd g00 g01
  have b1 := conv_comb_le _ _ (dG * U) mB dB hmB0 hmBd g10 g11
  have a0 := conv_comb_le _ _ (dB * (dG * U)) mA dA hmA0 hmAd b0 b1
  have heq :
      (dA - mA) * ((dB - mB) * ((dG - mG) * c0 + mG * (c0 + cG)) +
        mB * ((dG - mG) * (c0 + cB) + mG * (c0 + cB + cG))) +
      mA * ((dB - mB) * ((dG - mG) * (c0 + cA) + mG * (c0 + cA + cG)) +
        mB * ((dG - mG) * (c0 + cA + cB + cAB) + mG * (c0 + cA + cB + cG + cAB))) =
      dA * dB * dG * c0 + mA * dB * dG * cA + dA * mB * dG * cB +
      dA * dB * mG * cG + mA * mB * dG * cAB := by
    simp only [Int.mul_add, Int.sub_mul, Int.mul_sub, Int.mul_assoc]
    omega
  have hr : dA * (dB * (dG * U)) = dA * dB * dG * U := by
    simp only [Int.mul_assoc]
  omega

-- ============================================================================
-- 4. PART III: EXHAUSTIVE KERNEL VERIFICATION OF ALL {0, 1}^3 CORNER ACTIONS
--    ACROSS ALL 64 RIVAL STATES x 9 TRUE TYPES (109,503 CORNERS -> 0 VIOLS!)
-- ============================================================================

-- Channel corner option: (new_top, alpha in {0,1}, pay_mode in {0=zero, 1=P_tbl, 2=top*Q}, sub_val)
def cornerOpts (r1 : Nat) : List (Nat × Int × Nat × Nat) :=
  let base : List (Nat × Int × Nat × Nat) :=
    if r1 > 0 then [(r1, 0, 0, 0), (r1, 1, 2, r1)] else [(0, 0, 0, 0)]
  let strict := (List.range 4).foldl (fun acc s =>
    if s > r1 then
      let subs := (List.range s).foldl (fun a2 sub =>
        if sub ≥ r1 then (s, 1, 1, sub) :: a2 else a2) []
      (s, 1, 2, s) :: (subs ++ acc)
    else acc) []
  base ++ strict

def uTrueOf (ar1 br1 gr1 mt vt : Nat) : Int :=
  match mt with
  | 1 => if vt > ar1 then (vt : Int) * (qa_i vt br1 gr1 + qab_i vt br1 gr1) - pa_i vt ar1 br1 gr1 else 0
  | 2 => if vt > br1 then (vt : Int) * (qb_i ar1 vt gr1 + qab_i ar1 vt gr1) - pb_i vt ar1 br1 gr1 else 0
  | _ => if vt > gr1 then (vt : Int) * qg_i ar1 br1 vt - pg_i vt ar1 br1 gr1 else 0

def checkCornerTriple (u11 u12 u13 u21 u22 u23 u31 u32 u33 : Int)
    (oA oB oG : Nat × Int × Nat × Nat) : Bool :=
  let (na1, alA, pmA, subA) := oA
  let (nb1, alB, pmB, subB) := oB
  let (ng1, alG, pmG, subG) := oG
  let qa := qa_i na1 nb1 ng1
  let qb := qb_i na1 nb1 ng1
  let qab := qab_i na1 nb1 ng1
  let qg := qg_i na1 nb1 ng1
  let pA : Int := match pmA with
    | 0 => 0
    | 1 => pa_i na1 subA nb1 ng1
    | _ => (na1 : Int) * (qa + qab)
  let pB : Int := match pmB with
    | 0 => 0
    | 1 => pb_i nb1 na1 subB ng1
    | _ => (nb1 : Int) * (qb + qab)
  let pG : Int := match pmG with
    | 0 => 0
    | 1 => pg_i ng1 na1 nb1 subG
    | _ => (ng1 : Int) * qg
  let pay := pA + pB + pG
  let cov1 := alA * (qa + qab) + alG * qg
  let cov2 := alB * (qb + qab) + alG * qg
  let cov3 := (alA * alB) * qab + alG * qg
  (1 * cov1 - pay ≤ u11) &&
  (2 * cov1 - pay ≤ u12) &&
  (3 * cov1 - pay ≤ u13) &&
  (1 * cov2 - pay ≤ u21) &&
  (2 * cov2 - pay ≤ u22) &&
  (3 * cov2 - pay ≤ u23) &&
  (1 * cov3 - pay ≤ u31) &&
  (2 * cov3 - pay ≤ u32) &&
  (3 * cov3 - pay ≤ u33)

def checkAllCornersForAr1 (ar1 : Nat) : Bool :=
  let aOpts := cornerOpts ar1
  (List.range 4).all fun br1 =>
    let bOpts := cornerOpts br1
    (List.range 4).all fun gr1 =>
      let gOpts := cornerOpts gr1
      let u11 := uTrueOf ar1 br1 gr1 1 1
      let u12 := uTrueOf ar1 br1 gr1 1 2
      let u13 := uTrueOf ar1 br1 gr1 1 3
      let u21 := uTrueOf ar1 br1 gr1 2 1
      let u22 := uTrueOf ar1 br1 gr1 2 2
      let u23 := uTrueOf ar1 br1 gr1 2 3
      let u31 := uTrueOf ar1 br1 gr1 3 1
      let u32 := uTrueOf ar1 br1 gr1 3 2
      let u33 := uTrueOf ar1 br1 gr1 3 3
      aOpts.all fun oA =>
        bOpts.all fun oB =>
          gOpts.all fun oG =>
            checkCornerTriple u11 u12 u13 u21 u22 u23 u31 u32 u33 oA oB oG

theorem universal_corners_ar0 : checkAllCornersForAr1 0 = true := by decide
theorem universal_corners_ar1 : checkAllCornersForAr1 1 = true := by decide
theorem universal_corners_ar2 : checkAllCornersForAr1 2 = true := by decide
theorem universal_corners_ar3 : checkAllCornersForAr1 3 = true := by decide

theorem universal_fnp_all_corners_certified :
    checkAll64Local = true ∧
    checkAll256NptIr = true ∧
    checkAllCornersForAr1 0 = true ∧
    checkAllCornersForAr1 1 = true ∧
    checkAllCornersForAr1 2 = true ∧
    checkAllCornersForAr1 3 = true :=
  ⟨universal_feas_and_eff_12_13, universal_npt_and_ir,
   universal_corners_ar0, universal_corners_ar1, universal_corners_ar2, universal_corners_ar3⟩


-- ============================================================================
-- 3. LOWER HALF IN THE SHARED `RandMech` / `Axioms` CLASS — ZERO SORRY
-- ============================================================================

/-- Second-highest value in channel `m` (equals `topV P m` when top value has multiplicity >= 2). -/
def secondV (P : Prof) (m : Nat) : Nat :=
  if P m 3 ≥ 2 then 3
  else if P m 3 = 1 then (if P m 2 > 0 then 2 else if P m 1 > 0 then 1 else 0)
  else if P m 2 ≥ 2 then 2
  else if P m 2 = 1 then (if P m 1 > 0 then 1 else 0)
  else if P m 1 ≥ 2 then 1
  else 0

/-- The frozen 64-state D = 26 mechanism packaged as a `RandMech` in the shared class. -/
def mech12_13 : RandMech where
  D := D
  X := fun P m v =>
    let a1 := topV P 1; let b1 := topV P 2; let g1 := topV P 3
    if m = 1 ∧ v = a1 ∧ a1 > 0 then qa_i a1 b1 g1 + qab_i a1 b1 g1
    else if m = 2 ∧ v = b1 ∧ b1 > 0 then qb_i a1 b1 g1 + qab_i a1 b1 g1
    else if m = 3 ∧ v = g1 ∧ g1 > 0 then qg_i a1 b1 g1
    else 0
  Pay := fun P m v =>
    let a1 := topV P 1; let b1 := topV P 2; let g1 := topV P 3
    if m = 1 ∧ v = a1 ∧ a1 > 0 then
      if P 1 a1 = 1 then pa_i a1 (secondV P 1) b1 g1 else (a1 : Int) * (qa_i a1 b1 g1 + qab_i a1 b1 g1)
    else if m = 2 ∧ v = b1 ∧ b1 > 0 then
      if P 2 b1 = 1 then pb_i b1 a1 (secondV P 2) g1 else (b1 : Int) * (qb_i a1 b1 g1 + qab_i a1 b1 g1)
    else if m = 3 ∧ v = g1 ∧ g1 > 0 then
      if P 3 g1 = 1 then pg_i g1 a1 b1 (secondV P 3) else (g1 : Int) * qg_i a1 b1 g1
    else 0
  Y := fun P a b =>
    let a1 := topV P 1; let b1 := topV P 2; let g1 := topV P 3
    if a = a1 ∧ b = b1 ∧ a1 > 0 ∧ b1 > 0 then qab_i a1 b1 g1 else 0

-- Basic structural properties of topV and secondV
theorem topV_le3 (P : Prof) (m : Nat) : topV P m ≤ 3 := by
  unfold topV
  by_cases h3 : P m 3 > 0
  · simp [h3]
  · by_cases h2 : P m 2 > 0
    · simp [h3, h2]
    · by_cases h1 : P m 1 > 0
      · simp [h3, h2, h1]
      · simp [h3, h2, h1]

theorem topV_pos_mem (P : Prof) (m : Nat) (h : topV P m > 0) : P m (topV P m) > 0 := by
  unfold topV at h ⊢
  by_cases h3 : P m 3 > 0
  · simp [h3]
  · by_cases h2 : P m 2 > 0
    · simp [h3, h2]
    · by_cases h1 : P m 1 > 0
      · simp [h3, h2, h1]
      · simp [h3, h2, h1] at h

theorem topV_ge_of_pos (P : Prof) (m v : Nat) (hv1 : 1 ≤ v) (hv3 : v ≤ 3) (hp : P m v > 0) :
    v ≤ topV P m := by
  unfold topV
  have hv : v = 1 ∨ v = 2 ∨ v = 3 := by omega
  rcases hv with rfl | rfl | rfl
  · by_cases h3 : P m 3 > 0
    · simp [h3]
    · by_cases h2 : P m 2 > 0
      · simp [h3, h2]
      · simp [h3, h2, hp]
  · by_cases h3 : P m 3 > 0
    · simp [h3]
    · simp [h3, hp]
  · simp [hp]

theorem secondV_le_topV (P : Prof) (m : Nat) : secondV P m ≤ topV P m := by
  unfold secondV topV
  by_cases h3 : P m 3 ≥ 2
  · simp [h3, show P m 3 > 0 by omega]
  · by_cases h31 : P m 3 = 1
    · rw [h31]; simp only [show ¬((1 : Nat) ≥ 2) by decide, show (1 : Nat) > 0 by decide, ↓reduceIte]
      by_cases h2 : P m 2 > 0
      · simp [h2]
      · by_cases h1 : P m 1 > 0
        · simp [h2, h1]
        · simp [h2, h1]
    · have h30 : ¬(P m 3 > 0) := by omega
      simp only [h3, ↓reduceIte, h31, h30]
      by_cases h2 : P m 2 ≥ 2
      · simp [h2, show P m 2 > 0 by omega]
      · by_cases h21 : P m 2 = 1
        · rw [h21]; simp only [show ¬((1 : Nat) ≥ 2) by decide, show (1 : Nat) > 0 by decide, ↓reduceIte]
          by_cases h1 : P m 1 > 0
          · simp [h1]
          · simp [h1]
        · have h20 : ¬(P m 2 > 0) := by omega
          simp only [h2, ↓reduceIte, h21, h20]
          by_cases h1 : P m 1 ≥ 2
          · simp [h1, show P m 1 > 0 by omega]
          · simp [h1]

theorem opt_eq_optM2 (P : Prof) : opt P = optM2 (topV P 1) (topV P 2) (topV P 3) := by
  unfold opt optM2; split <;> omega

-- Extract per-state properties from `universal_feas_and_eff_12_13` & `universal_npt_and_ir`
theorem mem_range_iff {k n : Nat} : k ∈ List.range n ↔ k < n := List.mem_range

theorem state_local_ok {a b g : Nat} (ha : a ≤ 3) (hb : b ≤ 3) (hg : g ≤ 3) :
    qa_i a b g ≥ 0 ∧ qb_i a b g ≥ 0 ∧ qab_i a b g ≥ 0 ∧ qg_i a b g ≥ 0 ∧
    qa_i a b g + qb_i a b g + qab_i a b g + qg_i a b g ≤ D ∧
    (optM2 a b g = 0 ∨ 13 * wfM2 a b g ≥ 12 * optM2 a b g * D) := by
  have h := universal_feas_and_eff_12_13
  unfold checkAll64Local at h
  rw [List.all_eq_true] at h
  have h1 := h a (List.mem_range.mpr (by omega))
  rw [List.all_eq_true] at h1
  have h2 := h1 b (List.mem_range.mpr (by omega))
  rw [List.all_eq_true] at h2
  have h3 := h2 g (List.mem_range.mpr (by omega))
  unfold checkStateLocal at h3
  simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, beq_iff_eq] at h3
  exact ⟨h3.1.1.1.1.1, h3.1.1.1.1.2, h3.1.1.1.2, h3.1.1.2, h3.1.2, h3.2⟩

theorem state_npt_ir_ok {a b g : Nat} (ha : a ≤ 3) (hb : b ≤ 3) (hg : g ≤ 3) :
    (∀ a2, a2 ≤ a → a > 0 → 0 ≤ pa_i a a2 b g ∧ pa_i a a2 b g ≤ (a : Int) * (qa_i a b g + qab_i a b g)) ∧
    (∀ b2, b2 ≤ b → b > 0 → 0 ≤ pb_i b a b2 g ∧ pb_i b a b2 g ≤ (b : Int) * (qb_i a b g + qab_i a b g)) ∧
    (∀ g2, g2 ≤ g → g > 0 → 0 ≤ pg_i g a b g2 ∧ pg_i g a b g2 ≤ (g : Int) * qg_i a b g) := by
  have h := universal_npt_and_ir
  unfold checkAll256NptIr at h
  rw [List.all_eq_true] at h
  have h1 := h a (List.mem_range.mpr (by omega))
  rw [List.all_eq_true] at h1
  have h2 := h1 b (List.mem_range.mpr (by omega))
  rw [List.all_eq_true] at h2
  have h3 := h2 g (List.mem_range.mpr (by omega))
  simp only [Bool.and_eq_true, List.all_eq_true, Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq] at h3
  refine ⟨fun a2 ha2 hap => ?_, fun b2 hb2 hbp => ?_, fun g2 hg2 hgp => ?_⟩
  · rcases h3.1.1 a2 (List.mem_range.mpr (by omega)) with h0 | hok
    · omega
    · exact hok
  · rcases h3.1.2 b2 (List.mem_range.mpr (by omega)) with h0 | hok
    · omega
    · exact hok
  · rcases h3.2 g2 (List.mem_range.mpr (by omega)) with h0 | hok
    · omega
    · exact hok

-- Extra zero-channel boundary lemmas for qa_i, qb_i, qab_i, qg_i (certified by decide on 64 states!)
def checkZeroSupport : Bool :=
  (List.range 4).all fun a =>
    (List.range 4).all fun b =>
      (List.range 4).all fun g =>
        ((a != 0) || (qa_i a b g == 0 && qab_i a b g == 0)) &&
        ((b != 0) || (qb_i a b g == 0 && qab_i a b g == 0)) &&
        ((g != 0) || (qg_i a b g == 0))

theorem zero_support_ok : checkZeroSupport = true := by decide

theorem zero_support_facts {a b g : Nat} (ha : a ≤ 3) (hb : b ≤ 3) (hg : g ≤ 3) :
    (a = 0 → qa_i a b g = 0 ∧ qab_i a b g = 0) ∧
    (b = 0 → qb_i a b g = 0 ∧ qab_i a b g = 0) ∧
    (g = 0 → qg_i a b g = 0) := by
  have h := zero_support_ok
  unfold checkZeroSupport at h
  simp only [List.all_eq_true, List.mem_range, Bool.and_eq_true, Bool.or_eq_true, bne_iff_ne, beq_iff_eq] at h
  have h3 := h a (by omega) b (by omega) g (by omega)
  refine ⟨fun h0 => ?_, fun h0 => ?_, fun h0 => ?_⟩
  · rcases h3.1.1 with hn | hk
    · exact absurd h0 hn
    · exact hk
  · rcases h3.1.2 with hn | hk
    · exact absurd h0 hn
    · exact hk
  · rcases h3.2 with hn | hk
    · exact absurd h0 hn
    · exact hk

-- Helper: sumV of mech12_13.X and mech12_13.Y
theorem mech_sumX1 (P : Prof) :
    sumV (mech12_13.X P 1) = qa_i (topV P 1) (topV P 2) (topV P 3) + qab_i (topV P 1) (topV P 2) (topV P 3) := by
  have hz := zero_support_facts (topV_le3 P 1) (topV_le3 P 2) (topV_le3 P 3)
  have ht := topV_le3 P 1
  unfold sumV mech12_13; dsimp only
  have hc : topV P 1 = 0 ∨ topV P 1 = 1 ∨ topV P 1 = 2 ∨ topV P 1 = 3 := by omega
  rcases hc with h0 | h1 | h2 | h3
  · have := hz.1 h0; rw [h0] at this ⊢; simp; omega
  · rw [h1]; simp
  · rw [h2]; simp
  · rw [h3]; simp

theorem mech_sumX2 (P : Prof) :
    sumV (mech12_13.X P 2) = qb_i (topV P 1) (topV P 2) (topV P 3) + qab_i (topV P 1) (topV P 2) (topV P 3) := by
  have hz := zero_support_facts (topV_le3 P 1) (topV_le3 P 2) (topV_le3 P 3)
  have ht := topV_le3 P 2
  unfold sumV mech12_13; dsimp only
  have hc : topV P 2 = 0 ∨ topV P 2 = 1 ∨ topV P 2 = 2 ∨ topV P 2 = 3 := by omega
  rcases hc with h0 | h1 | h2 | h3
  · have := hz.2.1 h0; rw [h0] at this ⊢; simp; omega
  · rw [h1]; simp
  · rw [h2]; simp
  · rw [h3]; simp

theorem mech_sumX3 (P : Prof) :
    sumV (mech12_13.X P 3) = qg_i (topV P 1) (topV P 2) (topV P 3) := by
  have hz := zero_support_facts (topV_le3 P 1) (topV_le3 P 2) (topV_le3 P 3)
  have ht := topV_le3 P 3
  unfold sumV mech12_13; dsimp only
  have hc : topV P 3 = 0 ∨ topV P 3 = 1 ∨ topV P 3 = 2 ∨ topV P 3 = 3 := by omega
  rcases hc with h0 | h1 | h2 | h3
  · have := hz.2.2 h0; rw [h0] at this ⊢; simp; omega
  · rw [h1]; simp
  · rw [h2]; simp
  · rw [h3]; simp

theorem mech_sumY (P : Prof) :
    sumV (fun a => sumV (mech12_13.Y P a)) = qab_i (topV P 1) (topV P 2) (topV P 3) := by
  have hz := zero_support_facts (topV_le3 P 1) (topV_le3 P 2) (topV_le3 P 3)
  have ha := topV_le3 P 1; have hb := topV_le3 P 2
  unfold sumV mech12_13; dsimp only
  have hca : topV P 1 = 0 ∨ topV P 1 = 1 ∨ topV P 1 = 2 ∨ topV P 1 = 3 := by omega
  have hcb : topV P 2 = 0 ∨ topV P 2 = 1 ∨ topV P 2 = 2 ∨ topV P 2 = 3 := by omega
  rcases hca with h | h | h | h <;> rcases hcb with g | g | g | g
  · have := hz.1 h; rw [h, g] at this ⊢; simp; omega
  · have := hz.1 h; rw [h, g] at this ⊢; simp; omega
  · have := hz.1 h; rw [h, g] at this ⊢; simp; omega
  · have := hz.1 h; rw [h, g] at this ⊢; simp; omega
  · have := hz.2.1 g; rw [h, g] at this ⊢; simp; omega
  · rw [h, g]; simp
  · rw [h, g]; simp
  · rw [h, g]; simp
  · have := hz.2.1 g; rw [h, g] at this ⊢; simp; omega
  · rw [h, g]; simp
  · rw [h, g]; simp
  · rw [h, g]; simp
  · have := hz.2.1 g; rw [h, g] at this ⊢; simp; omega
  · rw [h, g]; simp
  · rw [h, g]; simp
  · rw [h, g]; simp

theorem mech_W_eq (P : Prof) :
    W mech12_13 P = wfM2 (topV P 1) (topV P 2) (topV P 3) := by
  have ha := topV_le3 P 1; have hb := topV_le3 P 2; have hg := topV_le3 P 3
  have hW1 : sumV (fun v => (v : Int) * mech12_13.X P 1 v) =
      (topV P 1 : Int) * (qa_i (topV P 1) (topV P 2) (topV P 3) + qab_i (topV P 1) (topV P 2) (topV P 3)) := by
    unfold sumV mech12_13; dsimp only
    have hc : topV P 1 = 0 ∨ topV P 1 = 1 ∨ topV P 1 = 2 ∨ topV P 1 = 3 := by omega
    rcases hc with h | h | h | h <;> rw [h] <;> simp
  have hW2 : sumV (fun v => (v : Int) * mech12_13.X P 2 v) =
      (topV P 2 : Int) * (qb_i (topV P 1) (topV P 2) (topV P 3) + qab_i (topV P 1) (topV P 2) (topV P 3)) := by
    unfold sumV mech12_13; dsimp only
    have hc : topV P 2 = 0 ∨ topV P 2 = 1 ∨ topV P 2 = 2 ∨ topV P 2 = 3 := by omega
    rcases hc with h | h | h | h <;> rw [h] <;> simp
  have hW3 : sumV (fun v => (v : Int) * mech12_13.X P 3 v) =
      (topV P 3 : Int) * qg_i (topV P 1) (topV P 2) (topV P 3) := by
    unfold sumV mech12_13; dsimp only
    have hc : topV P 3 = 0 ∨ topV P 3 = 1 ∨ topV P 3 = 2 ∨ topV P 3 = 3 := by omega
    rcases hc with h | h | h | h <;> rw [h] <;> simp
  unfold W wfM2; rw [hW1, hW2, hW3]
  have hcast : ((topV P 1 + topV P 2 : Nat) : Int) = (topV P 1 : Int) + (topV P 2 : Int) := Int.natCast_add _ _
  rw [hcast, Int.mul_add, Int.mul_add, Int.add_mul]
  omega

-- Corner evaluation lemma linking `universal_corners_ar0..3` to explicit Int inequality
def evalCorner (mt vt : Nat) (oA oB oG : Nat × Int × Nat × Nat) : Int :=
  let (na1, alA, pmA, subA) := oA
  let (nb1, alB, pmB, subB) := oB
  let (ng1, alG, pmG, subG) := oG
  let qa := qa_i na1 nb1 ng1
  let qb := qb_i na1 nb1 ng1
  let qab := qab_i na1 nb1 ng1
  let qg := qg_i na1 nb1 ng1
  let cov : Int :=
    match mt with
    | 1 => alA * (qa + qab) + alG * qg
    | 2 => alB * (qb + qab) + alG * qg
    | _ => (alA * alB) * qab + alG * qg
  let pA : Int := match pmA with
    | 0 => 0
    | 1 => pa_i na1 subA nb1 ng1
    | _ => (na1 : Int) * (qa + qab)
  let pB : Int := match pmB with
    | 0 => 0
    | 1 => pb_i nb1 na1 subB ng1
    | _ => (nb1 : Int) * (qb + qab)
  let pG : Int := match pmG with
    | 0 => 0
    | 1 => pg_i ng1 na1 nb1 subG
    | _ => (ng1 : Int) * qg
  (vt : Int) * cov - (pA + pB + pG)

theorem corner_le_uTrue {ar1 br1 gr1 mt vt : Nat}
    (ha : ar1 ≤ 3) (hb : br1 ≤ 3) (hg : gr1 ≤ 3)
    (hm : 1 ≤ mt ∧ mt ≤ 3) (hv : 1 ≤ vt ∧ vt ≤ 3)
    {oA oB oG} (hA : oA ∈ cornerOpts ar1) (hB : oB ∈ cornerOpts br1) (hG : oG ∈ cornerOpts gr1) :
    evalCorner mt vt oA oB oG ≤ uTrueOf ar1 br1 gr1 mt vt := by
  have hall : checkAllCornersForAr1 ar1 = true := by
    have hc : ar1 = 0 ∨ ar1 = 1 ∨ ar1 = 2 ∨ ar1 = 3 := by omega
    rcases hc with rfl | rfl | rfl | rfl
    · exact universal_corners_ar0
    · exact universal_corners_ar1
    · exact universal_corners_ar2
    · exact universal_corners_ar3
  unfold checkAllCornersForAr1 at hall
  rw [List.all_eq_true] at hall
  have h1 := hall br1 (List.mem_range.mpr (by omega))
  rw [List.all_eq_true] at h1
  have h2 := h1 gr1 (List.mem_range.mpr (by omega))
  rw [List.all_eq_true] at h2
  have h3 := h2 oA hA
  rw [List.all_eq_true] at h3
  have h4 := h3 oB hB
  rw [List.all_eq_true] at h4
  have h5 := h4 oG hG
  rcases oA with ⟨na1, alA, pmA, subA⟩
  rcases oB with ⟨nb1, alB, pmB, subB⟩
  rcases oG with ⟨ng1, alG, pmG, subG⟩
  unfold checkCornerTriple at h5
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h5
  have hmt : mt = 1 ∨ mt = 2 ∨ mt = 3 := by omega
  have hvt : vt = 1 ∨ vt = 2 ∨ vt = 3 := by omega
  rcases hmt with rfl | rfl | rfl <;> rcases hvt with rfl | rfl | rfl
  · exact h5.1.1.1.1.1.1.1.1
  · exact h5.1.1.1.1.1.1.1.2
  · exact h5.1.1.1.1.1.1.2
  · exact h5.1.1.1.1.1.2
  · exact h5.1.1.1.1.2
  · exact h5.1.1.1.2
  · exact h5.1.1.2
  · exact h5.1.2
  · exact h5.2

theorem uTrue_nonneg {ar1 br1 gr1 mt vt : Nat}
    (ha : ar1 ≤ 3) (hb : br1 ≤ 3) (hg : gr1 ≤ 3)
    (hm : 1 ≤ mt ∧ mt ≤ 3) (hv : 1 ≤ vt ∧ vt ≤ 3) :
    0 ≤ uTrueOf ar1 br1 gr1 mt vt := by
  unfold uTrueOf
  have hmc : mt = 1 ∨ mt = 2 ∨ mt = 3 := by omega
  rcases hmc with rfl | rfl | rfl
  · by_cases hgt : vt > ar1
    · simp only [hgt, ↓reduceIte]; have h := (state_npt_ir_ok hv.2 hb hg).1 ar1 (by omega) (by omega); omega
    · simp only [hgt, ↓reduceIte]; omega
  · by_cases hgt : vt > br1
    · simp only [hgt, ↓reduceIte]; have h := (state_npt_ir_ok ha hv.2 hg).2.1 br1 (by omega) (by omega); omega
    · simp only [hgt, ↓reduceIte]; omega
  · by_cases hgt : vt > gr1
    · simp only [hgt, ↓reduceIte]; have h := (state_npt_ir_ok ha hb hv.2).2.2 gr1 (by omega) (by omega); omega
    · simp only [hgt, ↓reduceIte]; omega

-- Membership helpers for `cornerOpts r` (r <= 3), proved cleanly by finite case split + decide!
theorem mem_cornerOpts_zero (r : Nat) (hr : r ≤ 3) : (r, (0 : Int), 0, 0) ∈ cornerOpts r := by
  have hc : r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 := by omega
  rcases hc with rfl | rfl | rfl | rfl <;> decide

theorem mem_cornerOpts_tie (r : Nat) (hr : r ≤ 3) (hp : r > 0) : (r, (1 : Int), 2, r) ∈ cornerOpts r := by
  have hc : r = 1 ∨ r = 2 ∨ r = 3 := by omega
  rcases hc with rfl | rfl | rfl <;> decide

theorem mem_cornerOpts_strict_tie (r s : Nat) (hr : r ≤ 3) (hs : s ≤ 3) (hgt : s > r) :
    (s, (1 : Int), 2, s) ∈ cornerOpts r := by
  have hcr : r = 0 ∨ r = 1 ∨ r = 2 := by omega
  have hcs : s = 1 ∨ s = 2 ∨ s = 3 := by omega
  rcases hcr with rfl | rfl | rfl <;> rcases hcs with rfl | rfl | rfl <;> first | omega | decide

theorem mem_cornerOpts_strict_uniq (r s sub : Nat) (hr : r ≤ 3) (hs : s ≤ 3) (hgt : s > r)
    (hsub1 : r ≤ sub) (hsub2 : sub < s) :
    (s, (1 : Int), 1, sub) ∈ cornerOpts r := by
  have hcr : r = 0 ∨ r = 1 ∨ r = 2 := by omega
  have hcs : s = 1 ∨ s = 2 ∨ s = 3 := by omega
  have hcsub : sub = 0 ∨ sub = 1 ∨ sub = 2 := by omega
  rcases hcr with rfl | rfl | rfl <;> rcases hcs with rfl | rfl | rfl <;> rcases hcsub with rfl | rfl | rfl
  all_goals first | omega | decide

-- Rival profile R = P - (m, v)
def rem1 (P : Prof) (m v : Nat) : Prof :=
  fun x y => if x = m ∧ y = v then P x y - 1 else P x y

theorem topV_add1_same (R P : Prof) (m v : Nat) (hv : 1 ≤ v ∧ v ≤ 3)
    (hP : ∀ y, P m y = R m y + (if y = v then 1 else 0)) :
    topV P m = max (topV R m) v ∧
    (v > topV R m → P m v = 1 ∧ secondV P m = topV R m) ∧
    (v = topV R m → P m v ≥ 2) := by
  have h1 := hP 1; have h2 := hP 2; have h3 := hP 3
  have hv_c : v = 1 ∨ v = 2 ∨ v = 3 := by omega
  rcases hv_c with rfl | rfl | rfl
  all_goals
    simp at h1 h2 h3
    unfold topV secondV
    rw [h1, h2, h3]
    by_cases c3 : R m 3 > 0 <;> by_cases c2 : R m 2 > 0 <;> by_cases c1 : R m 1 > 0 <;> simp_all <;> omega

theorem topV_eq_of_ch_eq (R P : Prof) (m : Nat) (h : ∀ y, P m y = R m y) :
    topV P m = topV R m := by
  unfold topV; rw [h 3, h 2, h 1]

theorem topV_add2_same (R P : Prof) (m v : Nat) (hv : 1 ≤ v ∧ v ≤ 3)
    (hP : ∀ y, P m y = R m y + (if y = v then 2 else 0)) :
    topV P m = max (topV R m) v ∧ P m v ≥ 2 := by
  have h1 := hP 1; have h2 := hP 2; have h3 := hP 3
  have hv_c : v = 1 ∨ v = 2 ∨ v = 3 := by omega
  rcases hv_c with rfl | rfl | rfl
  all_goals
    simp at h1 h2 h3
    unfold topV
    rw [h1, h2, h3]
    by_cases c3 : R m 3 > 0 <;> by_cases c2 : R m 2 > 0 <;> by_cases c1 : R m 1 > 0 <;> simp_all <;> omega

theorem topV_add2_diff (R P : Prof) (m v1 v2 : Nat) (hv1 : 1 ≤ v1 ∧ v1 ≤ 3) (hv2 : 1 ≤ v2 ∧ v2 ≤ 3)
    (hne : v1 ≠ v2)
    (hP : ∀ y, P m y = R m y + (if y = v1 then 1 else 0) + (if y = v2 then 1 else 0)) :
    topV P m = max (topV R m) (max v1 v2) ∧
    (v1 > v2 → v1 > topV R m → P m v1 = 1 ∧ topV R m ≤ secondV P m ∧ secondV P m < v1) ∧
    (v2 > v1 → v2 > topV R m → P m v2 = 1 ∧ topV R m ≤ secondV P m ∧ secondV P m < v2) ∧
    (v1 = topV R m → P m v1 ≥ 2) ∧
    (v2 = topV R m → P m v2 ≥ 2) := by
  have h1 := hP 1; have h2 := hP 2; have h3 := hP 3
  have hc1 : v1 = 1 ∨ v1 = 2 ∨ v1 = 3 := by omega
  have hc2 : v2 = 1 ∨ v2 = 2 ∨ v2 = 3 := by omega
  rcases hc1 with rfl | rfl | rfl <;> rcases hc2 with rfl | rfl | rfl
  all_goals first | omega | (
    simp at h1 h2 h3
    unfold topV secondV
    rw [h1, h2, h3]
    by_cases c3 : R m 3 > 0 <;> by_cases c2 : R m 2 > 0 <;> by_cases c1 : R m 1 > 0 <;> simp_all <;> omega)

/-- Truthful aggregate utility of `(m, v)` in `mech12_13` equals `uTrueOf` on the rival summary `R = P - (m,v)`. -/
theorem mech_U_eq_uTrue (P : Prof) (m v : Nat) (hg : grid m v) (hp : P m v ≥ 1) :
    let R := rem1 P m v
    U mech12_13 P m v = uTrueOf (topV R 1) (topV R 2) (topV R 3) m v ∧
    (v > topV R m → P m v = 1) ∧
    (v ≤ topV R m → U mech12_13 P m v = 0) := by
  intro R
  have hch_same : ∀ y, P m y = R m y + (if y = v then 1 else 0) := by
    intro y; dsimp only [R, rem1]
    by_cases hy : y = v
    · subst hy; simp; omega
    · simp [hy]
  have hch_oth : ∀ c, c ≠ m → ∀ y, P c y = R c y := by
    intro c hc y; dsimp only [R, rem1]; simp [hc]
  have hadd := topV_add1_same R P m v ⟨hg.2.2.1, hg.2.2.2⟩ hch_same
  have hvpos : v > 0 := by unfold grid at hg; omega
  have hm : m = 1 ∨ m = 2 ∨ m = 3 := by unfold grid at hg; omega
  have h12 : (1 : Nat) ≠ 2 := by decide
  have h13 : (1 : Nat) ≠ 3 := by decide
  have h21 : (2 : Nat) ≠ 1 := by decide
  have h23 : (2 : Nat) ≠ 3 := by decide
  have h31 : (3 : Nat) ≠ 1 := by decide
  have h32 : (3 : Nat) ≠ 2 := by decide
  rcases hm with rfl | rfl | rfl
  · have hb : topV P 2 = topV R 2 := topV_eq_of_ch_eq R P 2 (hch_oth 2 (by omega))
    have hg1 : topV P 3 = topV R 3 := topV_eq_of_ch_eq R P 3 (hch_oth 3 (by omega))
    by_cases hgt : v > topV R 1
    · have h1 := hadd.2.1 hgt
      have htop : topV P 1 = v := by omega
      refine ⟨?_, fun _ => h1.1, fun h => by omega⟩
      unfold U mech12_13 uTrueOf; dsimp only; rw [hb, hg1, htop, h1.1, h1.2]
      simp only [hgt, hvpos, and_self, ↓reduceIte]
    · have htop : topV P 1 = topV R 1 := by omega
      by_cases heq : v = topV R 1
      · have hge2 : P 1 v ≠ 1 := by have := hadd.2.2 heq; omega
        have heqU : U mech12_13 P 1 v = 0 := by
          unfold U mech12_13; dsimp only; rw [hb, hg1, htop, ← heq]
          simp only [hvpos, hge2, and_self, ↓reduceIte]; omega
        have heqT : uTrueOf (topV R 1) (topV R 2) (topV R 3) 1 v = 0 := by
          unfold uTrueOf; simp only [hgt, ↓reduceIte]
        exact ⟨by rw [heqU, heqT], fun h => by omega, fun _ => heqU⟩
      · have hne : v ≠ topV P 1 := by omega
        have heqU : U mech12_13 P 1 v = 0 := by
          unfold U mech12_13; dsimp only; rw [hb, hg1]
          simp only [hne, h12, h13, false_and, and_false, ↓reduceIte]; omega
        have heqT : uTrueOf (topV R 1) (topV R 2) (topV R 3) 1 v = 0 := by
          unfold uTrueOf; simp only [hgt, ↓reduceIte]
        exact ⟨by rw [heqU, heqT], fun h => by omega, fun _ => heqU⟩
  · have ha : topV P 1 = topV R 1 := topV_eq_of_ch_eq R P 1 (hch_oth 1 (by omega))
    have hg1 : topV P 3 = topV R 3 := topV_eq_of_ch_eq R P 3 (hch_oth 3 (by omega))
    by_cases hgt : v > topV R 2
    · have h1 := hadd.2.1 hgt
      have htop : topV P 2 = v := by omega
      refine ⟨?_, fun _ => h1.1, fun h => by omega⟩
      unfold U mech12_13 uTrueOf; dsimp only; rw [ha, hg1, htop, h1.1, h1.2]
      simp only [h21, false_and, hgt, hvpos, and_self, ↓reduceIte]
    · have htop : topV P 2 = topV R 2 := by omega
      by_cases heq : v = topV R 2
      · have hge2 : P 2 v ≠ 1 := by have := hadd.2.2 heq; omega
        have heqU : U mech12_13 P 2 v = 0 := by
          unfold U mech12_13; dsimp only; rw [ha, hg1, htop, ← heq]
          simp only [h21, false_and, hvpos, hge2, and_self, ↓reduceIte]; omega
        have heqT : uTrueOf (topV R 1) (topV R 2) (topV R 3) 2 v = 0 := by
          unfold uTrueOf; simp only [hgt, ↓reduceIte]
        exact ⟨by rw [heqU, heqT], fun h => by omega, fun _ => heqU⟩
      · have hne : v ≠ topV P 2 := by omega
        have heqU : U mech12_13 P 2 v = 0 := by
          unfold U mech12_13; dsimp only; rw [ha, hg1]
          simp only [h21, h23, hne, false_and, and_false, ↓reduceIte]; omega
        have heqT : uTrueOf (topV R 1) (topV R 2) (topV R 3) 2 v = 0 := by
          unfold uTrueOf; simp only [hgt, ↓reduceIte]
        exact ⟨by rw [heqU, heqT], fun h => by omega, fun _ => heqU⟩
  · have ha : topV P 1 = topV R 1 := topV_eq_of_ch_eq R P 1 (hch_oth 1 (by omega))
    have hb : topV P 2 = topV R 2 := topV_eq_of_ch_eq R P 2 (hch_oth 2 (by omega))
    by_cases hgt : v > topV R 3
    · have h1 := hadd.2.1 hgt
      have htop : topV P 3 = v := by omega
      refine ⟨?_, fun _ => h1.1, fun h => by omega⟩
      unfold U mech12_13 uTrueOf; dsimp only; rw [ha, hb, htop, h1.1, h1.2]
      simp only [h31, h32, false_and, hgt, hvpos, and_self, ↓reduceIte]
    · have htop : topV P 3 = topV R 3 := by omega
      by_cases heq : v = topV R 3
      · have hge2 : P 3 v ≠ 1 := by have := hadd.2.2 heq; omega
        have heqU : U mech12_13 P 3 v = 0 := by
          unfold U mech12_13; dsimp only; rw [ha, hb, htop, ← heq]
          simp only [h31, h32, false_and, hvpos, hge2, and_self, ↓reduceIte]; omega
        have heqT : uTrueOf (topV R 1) (topV R 2) (topV R 3) 3 v = 0 := by
          unfold uTrueOf; simp only [hgt, ↓reduceIte]
        exact ⟨by rw [heqU, heqT], fun h => by omega, fun _ => heqU⟩
      · have hne : v ≠ topV P 3 := by omega
        have heqU : U mech12_13 P 3 v = 0 := by
          unfold U mech12_13; dsimp only; rw [ha, hb]
          simp only [h31, h32, hne, false_and, and_false, ↓reduceIte]; omega
        have heqT : uTrueOf (topV R 1) (topV R 2) (topV R 3) 3 v = 0 := by
          unfold uTrueOf; simp only [hgt, ↓reduceIte]
        exact ⟨by rw [heqU, heqT], fun h => by omega, fun _ => heqU⟩

/-- One-channel active-corner bound for `mech12_13`: if `P'` differs from rival `R` ONLY in channel `m'`
    (and `P' m' v'` has `v' = topV P' m'` with valid corner option in `cornerOpts (topV R m')`),
    then `covv m' m v * X P' m' v' - Pay P' m' v' ≤ uTrueOf (topV R 1) (topV R 2) (topV R 3) m v`. -/
theorem single_channel_bound (R P' : Prof) (m v m' v' : Nat)
    (hgm : grid m v) (hgm' : grid m' v')
    (hoth : ∀ c, c ≠ m' → topV P' c = topV R c)
    (hopt : (v' = topV P' m' ∧
      ((P' m' v' = 1 ∧ (v', (1 : Int), 1, secondV P' m') ∈ cornerOpts (topV R m')) ∨
       (P' m' v' ≠ 1 ∧ (v', (1 : Int), 2, v') ∈ cornerOpts (topV R m')))) ∨
      v' ≠ topV P' m') :
    covv m' m v * mech12_13.X P' m' v' - mech12_13.Pay P' m' v' ≤
    uTrueOf (topV R 1) (topV R 2) (topV R 3) m v := by
  have haR := topV_le3 R 1; have hbR := topV_le3 R 2; have hgR := topV_le3 R 3
  have hgnn := uTrue_nonneg haR hbR hgR ⟨hgm.1, hgm.2.1⟩ ⟨hgm.2.2.1, hgm.2.2.2⟩
  rcases hopt with ⟨hvtop, hmem⟩ | hne
  · have hm'c : m' = 1 ∨ m' = 2 ∨ m' = 3 := by unfold grid at hgm'; omega
    have hmc : m = 1 ∨ m = 2 ∨ m = 3 := by unfold grid at hgm; omega
    have hvpos : v' > 0 := by unfold grid at hgm'; omega
    rcases hm'c with rfl | rfl | rfl
    · have hb := hoth 2 (by omega); have hg := hoth 3 (by omega)
      rcases hmem with ⟨hc1, hco⟩ | ⟨hc2, hco⟩
      · have hle := corner_le_uTrue haR hbR hgR ⟨hgm.1, hgm.2.1⟩ ⟨hgm.2.2.1, hgm.2.2.2⟩
          hco (mem_cornerOpts_zero _ hbR) (mem_cornerOpts_zero _ hgR)
        unfold evalCorner at hle; unfold mech12_13 covv; dsimp only at hle ⊢
        rw [← hvtop, hb, hg, hc1]
        rcases hmc with rfl | rfl | rfl <;> simp [hvpos] at hle ⊢ <;> omega
      · have hle := corner_le_uTrue haR hbR hgR ⟨hgm.1, hgm.2.1⟩ ⟨hgm.2.2.1, hgm.2.2.2⟩
          hco (mem_cornerOpts_zero _ hbR) (mem_cornerOpts_zero _ hgR)
        unfold evalCorner at hle; unfold mech12_13 covv; dsimp only at hle ⊢
        rw [← hvtop, hb, hg]
        rcases hmc with rfl | rfl | rfl <;> simp [hvpos, hc2] at hle ⊢ <;> omega
    · have ha := hoth 1 (by omega); have hg := hoth 3 (by omega)
      rcases hmem with ⟨hc1, hco⟩ | ⟨hc2, hco⟩
      · have hle := corner_le_uTrue haR hbR hgR ⟨hgm.1, hgm.2.1⟩ ⟨hgm.2.2.1, hgm.2.2.2⟩
          (mem_cornerOpts_zero _ haR) hco (mem_cornerOpts_zero _ hgR)
        unfold evalCorner at hle; unfold mech12_13 covv; dsimp only at hle ⊢
        rw [← hvtop, ha, hg, hc1]
        rcases hmc with rfl | rfl | rfl <;> simp [hvpos] at hle ⊢ <;> omega
      · have hle := corner_le_uTrue haR hbR hgR ⟨hgm.1, hgm.2.1⟩ ⟨hgm.2.2.1, hgm.2.2.2⟩
          (mem_cornerOpts_zero _ haR) hco (mem_cornerOpts_zero _ hgR)
        unfold evalCorner at hle; unfold mech12_13 covv; dsimp only at hle ⊢
        rw [← hvtop, ha, hg]
        rcases hmc with rfl | rfl | rfl <;> simp [hvpos, hc2] at hle ⊢ <;> omega
    · have ha := hoth 1 (by omega); have hb := hoth 2 (by omega)
      rcases hmem with ⟨hc1, hco⟩ | ⟨hc2, hco⟩
      · have hle := corner_le_uTrue haR hbR hgR ⟨hgm.1, hgm.2.1⟩ ⟨hgm.2.2.1, hgm.2.2.2⟩
          (mem_cornerOpts_zero _ haR) (mem_cornerOpts_zero _ hbR) hco
        unfold evalCorner at hle; unfold mech12_13 covv; dsimp only at hle ⊢
        rw [← hvtop, ha, hb, hc1]
        rcases hmc with rfl | rfl | rfl <;> simp [hvpos] at hle ⊢ <;> omega
      · have hle := corner_le_uTrue haR hbR hgR ⟨hgm.1, hgm.2.1⟩ ⟨hgm.2.2.1, hgm.2.2.2⟩
          (mem_cornerOpts_zero _ haR) (mem_cornerOpts_zero _ hbR) hco
        unfold evalCorner at hle; unfold mech12_13 covv; dsimp only at hle ⊢
        rw [← hvtop, ha, hb]
        rcases hmc with rfl | rfl | rfl <;> simp [hvpos, hc2] at hle ⊢ <;> omega
  · -- v' ≠ topV P' m' -> X = Pay = 0!
    have hm'c : m' = 1 ∨ m' = 2 ∨ m' = 3 := by unfold grid at hgm'; omega
    unfold mech12_13; dsimp only
    rcases hm'c with rfl | rfl | rfl <;> simp [hne] <;> omega

/-- Channel corner-option extractor when adding a single bid `(m', v')` to rival `R` on channel `m'`. -/
theorem ch_opt_of_add1 (R P' : Prof) (m' v' : Nat) (hv' : 1 ≤ v' ∧ v' ≤ 3)
    (hch : ∀ y, P' m' y = R m' y + (if y = v' then 1 else 0)) :
    (v' = topV P' m' ∧
      ((P' m' v' = 1 ∧ (v', (1 : Int), 1, secondV P' m') ∈ cornerOpts (topV R m')) ∨
       (P' m' v' ≠ 1 ∧ (v', (1 : Int), 2, v') ∈ cornerOpts (topV R m')))) ∨
    v' ≠ topV P' m' := by
  have hadd := topV_add1_same R P' m' v' hv' hch
  have hr := topV_le3 R m'
  by_cases hgt : v' > topV R m'
  · left; refine ⟨by omega, Or.inl ⟨(hadd.2.1 hgt).1, ?_⟩⟩
    rw [(hadd.2.1 hgt).2]
    exact mem_cornerOpts_strict_uniq (topV R m') v' (topV R m') hr hv'.2 hgt (by omega) hgt
  · by_cases heq : v' = topV R m'
    · left; refine ⟨by omega, Or.inr ⟨by have := hadd.2.2 heq; omega, ?_⟩⟩
      rw [heq]; exact mem_cornerOpts_tie (topV R m') hr (by omega)
    · right; omega

/-- Helper to scale a single-unit inequality `rhs ≤ uTrue` by `(P m v, mult)` using `mech_U_eq_uTrue`. -/
theorem scale_by_truthful (P : Prof) (m v : Nat) (hg : grid m v) (hp : P m v ≥ 1)
    (mult rhs : Int) (_hm1 : mult ≥ 1)
    (hbound : rhs ≤ mult * uTrueOf (topV (rem1 P m v) 1) (topV (rem1 P m v) 2) (topV (rem1 P m v) 3) m v) :
    mult * U mech12_13 P m v ≥ (P m v : Int) * rhs := by
  have hu := mech_U_eq_uTrue P m v hg hp
  by_cases hgt : v > topV (rem1 P m v) m
  · have hc1 : P m v = 1 := hu.2.1 hgt
    rw [hu.1, hc1]; simp only [Int.ofNat_one, Int.one_mul]; exact hbound
  · have hle : v ≤ topV (rem1 P m v) m := by omega
    have hu0 : U mech12_13 P m v = 0 := hu.2.2 hle
    have hut0 : uTrueOf (topV (rem1 P m v) 1) (topV (rem1 P m v) 2) (topV (rem1 P m v) 3) m v = 0 := by omega
    rw [hut0, Int.mul_zero] at hbound
    rw [hu0, Int.mul_zero]
    have hmul := Int.mul_le_mul_of_nonneg_left hbound (by omega : (0 : Int) ≤ (P m v : Int))
    rw [Int.mul_zero] at hmul; exact hmul

/-- Two-channel bilinear corner bound for `fnpDiff` with `m1 ≠ m2` (covers ALL 6 ordered distinct channel pairs). -/
theorem two_channel_bound (R P'' : Prof) (m v m1 v1 m2 v2 : Nat)
    (hgm : grid m v) (hg1 : grid m1 v1) (hg2 : grid m2 v2) (hne : m1 ≠ m2)
    (hch1 : ∀ y, P'' m1 y = R m1 y + (if y = v1 then 1 else 0))
    (hch2 : ∀ y, P'' m2 y = R m2 y + (if y = v2 then 1 else 0))
    (hch3 : ∀ c, c ≠ m1 → c ≠ m2 → ∀ y, P'' c y = R c y) :
    (P'' m2 v2 : Int) * (covv m1 m v * mech12_13.X P'' m1 v1 - mech12_13.Pay P'' m1 v1) +
    (P'' m1 v1 : Int) * (covv m2 m v * mech12_13.X P'' m2 v2 - mech12_13.Pay P'' m2 v2) +
    (if m = 3 ∧ m1 = 1 ∧ m2 = 2 then (v : Int) * mech12_13.Y P'' v1 v2 else 0)
    ≤ (P'' m1 v1 : Int) * (P'' m2 v2 : Int) * uTrueOf (topV R 1) (topV R 2) (topV R 3) m v := by
  have haR := topV_le3 R 1; have hbR := topV_le3 R 2; have hgR := topV_le3 R 3
  have hc1_pos : P'' m1 v1 ≥ 1 := by have := hch1 v1; simp at this; omega
  have hc2_pos : P'' m2 v2 ≥ 1 := by have := hch2 v2; simp at this; omega
  have hadd1 := topV_add1_same R P'' m1 v1 ⟨hg1.2.2.1, hg1.2.2.2⟩ hch1
  have hadd2 := topV_add1_same R P'' m2 v2 ⟨hg2.2.2.1, hg2.2.2.2⟩ hch2
  let c1 : Int := (P'' m1 v1 : Int)
  let c2 : Int := (P'' m2 v2 : Int)
  let A : Int := covv m1 m v * mech12_13.X P'' m1 v1 - mech12_13.Pay P'' m1 v1
  let B : Int := covv m2 m v * mech12_13.X P'' m2 v2 - mech12_13.Pay P'' m2 v2
  let C : Int := if m = 3 ∧ m1 = 1 ∧ m2 = 2 then (v : Int) * mech12_13.Y P'' v1 v2 else 0
  let U0 : Int := uTrueOf (topV R 1) (topV R 2) (topV R 3) m v
  have hU0 : 0 ≤ U0 := uTrue_nonneg haR hbR hgR ⟨hgm.1, hgm.2.1⟩ ⟨hgm.2.2.1, hgm.2.2.2⟩
  -- Build a channel option pair (o0, o1) for a channel ch with added bid v_ch:
  -- When v_ch < topV R ch: term is 0, C is 0, and topV P'' ch = topV R ch!
  -- When v_ch = topV R ch: c_ch >= 2, BOTH (r, 0, 0, 0) and (r, 1, 2, r) are in cornerOpts r!
  -- When v_ch > topV R ch: c_ch = 1, and (v_ch, 1, 1, r) is in cornerOpts r!
  -- First handle the case where either v1 ≠ topV P'' m1 or v2 ≠ topV P'' m2 (no active term on that channel -> C = 0)!
  by_cases h1top : v1 = topV P'' m1
  · by_cases h2top : v2 = topV P'' m2
    · -- Both channels active at their new top values!
      -- Define helper: for channel ch with added bid v_ch = topV P'' ch, the active corner option o1(ch)
      -- is (v_ch, 1, 1, topV R ch) if P'' ch v_ch = 1, else (v_ch, 1, 2, v_ch).
      have hopt1 := ch_opt_of_add1 R P'' m1 v1 ⟨hg1.2.2.1, hg1.2.2.2⟩ hch1
      have hopt2 := ch_opt_of_add1 R P'' m2 v2 ⟨hg2.2.2.1, hg2.2.2.2⟩ hch2
      have ho1_mem : (if P'' m1 v1 = 1 then (v1, (1 : Int), 1, secondV P'' m1) else (v1, (1 : Int), 2, v1)) ∈ cornerOpts (topV R m1) := by
        rcases hopt1 with ⟨_, ⟨h1, hmem⟩ | ⟨h2, hmem⟩⟩ | hno
        · simp only [h1, ↓reduceIte]; exact hmem
        · simp only [h2, ↓reduceIte]; exact hmem
        · exact absurd h1top hno
      have ho2_mem : (if P'' m2 v2 = 1 then (v2, (1 : Int), 1, secondV P'' m2) else (v2, (1 : Int), 2, v2)) ∈ cornerOpts (topV R m2) := by
        rcases hopt2 with ⟨_, ⟨h1, hmem⟩ | ⟨h2, hmem⟩⟩ | hno
        · simp only [h1, ↓reduceIte]; exact hmem
        · simp only [h2, ↓reduceIte]; exact hmem
        · exact absurd h2top hno
      -- Prove A + B + C ≤ U0 (the (1, 1) corner!) with explicit 6-pair channel dispatch
      have h11 : A + B + C ≤ U0 := by
        have hmc : m = 1 ∨ m = 2 ∨ m = 3 := by unfold grid at hgm; omega
        have hm1c : m1 = 1 ∨ m1 = 2 ∨ m1 = 3 := by unfold grid at hg1; omega
        have hm2c : m2 = 1 ∨ m2 = 2 ∨ m2 = 3 := by unfold grid at hg2; omega
        have hv1p : v1 > 0 := by unfold grid at hg1; omega
        have hv2p : v2 > 0 := by unfold grid at hg2; omega
        rcases hm1c with rfl | rfl | rfl <;> rcases hm2c with rfl | rfl | rfl
        · omega
        · have h3eq := topV_eq_of_ch_eq R P'' 3 (hch3 3 (by omega) (by omega))
          have hle := corner_le_uTrue haR hbR hgR ⟨hgm.1, hgm.2.1⟩ ⟨hgm.2.2.1, hgm.2.2.2⟩ ho1_mem ho2_mem (mem_cornerOpts_zero _ hgR)
          dsimp only [A, B, C, U0]; unfold evalCorner at hle; unfold mech12_13 covv; dsimp only at hle ⊢
          rw [← h1top, ← h2top, h3eq]
          rcases hmc with rfl | rfl | rfl <;> (by_cases h1 : P'' 1 v1 = 1 <;> by_cases h2 : P'' 2 v2 = 1 <;> simp [h1, h2, hv1p, hv2p, Int.mul_add] at hle ⊢ <;> omega)
        · have h3eq := topV_eq_of_ch_eq R P'' 2 (hch3 2 (by omega) (by omega))
          have hle := corner_le_uTrue haR hbR hgR ⟨hgm.1, hgm.2.1⟩ ⟨hgm.2.2.1, hgm.2.2.2⟩ ho1_mem (mem_cornerOpts_zero _ hbR) ho2_mem
          dsimp only [A, B, C, U0]; unfold evalCorner at hle; unfold mech12_13 covv; dsimp only at hle ⊢
          rw [← h1top, ← h2top, h3eq]
          rcases hmc with rfl | rfl | rfl <;> (by_cases h1 : P'' 1 v1 = 1 <;> by_cases h2 : P'' 3 v2 = 1 <;> simp [h1, h2, hv1p, hv2p, Int.mul_add] at hle ⊢ <;> omega)
        · have h3eq := topV_eq_of_ch_eq R P'' 3 (hch3 3 (by omega) (by omega))
          have hle := corner_le_uTrue haR hbR hgR ⟨hgm.1, hgm.2.1⟩ ⟨hgm.2.2.1, hgm.2.2.2⟩ ho2_mem ho1_mem (mem_cornerOpts_zero _ hgR)
          have hqab_nn : (v : Int) * qab_i v2 v1 (topV R 3) ≥ 0 :=
            Int.mul_nonneg (by omega) (state_local_ok hg2.2.2.2 hg1.2.2.2 hgR).2.2.1
          dsimp only [A, B, C, U0]; unfold evalCorner at hle; unfold mech12_13 covv; dsimp only at hle ⊢
          rw [← h1top, ← h2top, h3eq]
          rcases hmc with rfl | rfl | rfl <;> (by_cases h1 : P'' 2 v1 = 1 <;> by_cases h2 : P'' 1 v2 = 1 <;> simp [h1, h2, hv1p, hv2p, Int.mul_add] at hle ⊢ <;> omega)
        · omega
        · have h3eq := topV_eq_of_ch_eq R P'' 1 (hch3 1 (by omega) (by omega))
          have hle := corner_le_uTrue haR hbR hgR ⟨hgm.1, hgm.2.1⟩ ⟨hgm.2.2.1, hgm.2.2.2⟩ (mem_cornerOpts_zero _ haR) ho1_mem ho2_mem
          dsimp only [A, B, C, U0]; unfold evalCorner at hle; unfold mech12_13 covv; dsimp only at hle ⊢
          rw [← h1top, ← h2top, h3eq]
          rcases hmc with rfl | rfl | rfl <;> (by_cases h1 : P'' 2 v1 = 1 <;> by_cases h2 : P'' 3 v2 = 1 <;> simp [h1, h2, hv1p, hv2p, Int.mul_add] at hle ⊢ <;> omega)
        · have h3eq := topV_eq_of_ch_eq R P'' 2 (hch3 2 (by omega) (by omega))
          have hle := corner_le_uTrue haR hbR hgR ⟨hgm.1, hgm.2.1⟩ ⟨hgm.2.2.1, hgm.2.2.2⟩ ho2_mem (mem_cornerOpts_zero _ hbR) ho1_mem
          dsimp only [A, B, C, U0]; unfold evalCorner at hle; unfold mech12_13 covv; dsimp only at hle ⊢
          rw [← h1top, ← h2top, h3eq]
          rcases hmc with rfl | rfl | rfl <;> (by_cases h1 : P'' 3 v1 = 1 <;> by_cases h2 : P'' 1 v2 = 1 <;> simp [h1, h2, hv1p, hv2p, Int.mul_add] at hle ⊢ <;> omega)
        · have h3eq := topV_eq_of_ch_eq R P'' 1 (hch3 1 (by omega) (by omega))
          have hle := corner_le_uTrue haR hbR hgR ⟨hgm.1, hgm.2.1⟩ ⟨hgm.2.2.1, hgm.2.2.2⟩ (mem_cornerOpts_zero _ haR) ho2_mem ho1_mem
          dsimp only [A, B, C, U0]; unfold evalCorner at hle; unfold mech12_13 covv; dsimp only at hle ⊢
          rw [← h1top, ← h2top, h3eq]
          rcases hmc with rfl | rfl | rfl <;> (by_cases h1 : P'' 3 v1 = 1 <;> by_cases h2 : P'' 2 v2 = 1 <;> simp [h1, h2, hv1p, hv2p, Int.mul_add] at hle ⊢ <;> omega)
        · omega
      -- Reusable helpers for (1,0) corner A ≤ U0 (when topV P'' m2 = topV R m2) and (0,1) corner B ≤ U0 (when topV P'' m1 = topV R m1)
      have mk_h10 : topV P'' m2 = topV R m2 → A ≤ U0 := fun h2eq => by
        exact single_channel_bound R P'' m v m1 v1 hgm hg1
          (fun c hc => if h2 : c = m2 then (by rw [h2]; exact h2eq) else topV_eq_of_ch_eq R P'' c (hch3 c hc h2)) hopt1
      have mk_h01 : topV P'' m1 = topV R m1 → B ≤ U0 := fun h1eq => by
        exact single_channel_bound R P'' m v m2 v2 hgm hg2
          (fun c hc => if h1 : c = m1 then (by rw [h1]; exact h1eq) else topV_eq_of_ch_eq R P'' c (hch3 c h1 hc)) hopt2
      -- Now split on whether c1 = 1 vs c1 >= 2, and c2 = 1 vs c2 >= 2!
      by_cases hc1eq : P'' m1 v1 = 1
      · by_cases hc2eq : P'' m2 v2 = 1
        · change c2 * A + c1 * B + C ≤ c1 * c2 * U0
          have hc11 : c1 = 1 := by dsimp only [c1]; omega
          have hc21 : c2 = 1 := by dsimp only [c2]; omega
          rw [hc11, hc21]; simp only [Int.one_mul]; exact h11
        · have hv2r : v2 = topV R m2 := by
            by_cases hgt : v2 > topV R m2
            · exact absurd (hadd2.2.1 hgt).1 hc2eq
            · omega
          have h10 : A ≤ U0 := mk_h10 (by omega)
          have hcc := conv_comb_le A (A + B + C) U0 1 c2 (by omega) (by dsimp only [c2]; omega) h10 h11
          have hc11 : c1 = 1 := by dsimp only [c1]; omega
          have hmul : (c2 - 1) * A + 1 * (A + B + C) = c2 * A + B + C := by
            rw [Int.sub_mul]; omega
          change c2 * A + c1 * B + C ≤ c1 * c2 * U0
          rw [hc11, Int.one_mul, Int.one_mul]; omega
      · by_cases hc2eq : P'' m2 v2 = 1
        · have hv1r : v1 = topV R m1 := by
            by_cases hgt : v1 > topV R m1
            · exact absurd (hadd1.2.1 hgt).1 hc1eq
            · omega
          have h01 : B ≤ U0 := mk_h01 (by omega)
          have hcc := conv_comb_le B (A + B + C) U0 1 c1 (by omega) (by dsimp only [c1]; omega) h01 h11
          have hc21 : c2 = 1 := by dsimp only [c2]; omega
          have hmul : (c1 - 1) * B + 1 * (A + B + C) = A + c1 * B + C := by
            rw [Int.sub_mul]; omega
          change c2 * A + c1 * B + C ≤ c1 * c2 * U0
          rw [hc21, Int.one_mul, Int.mul_one]; omega
        · have hv1r : v1 = topV R m1 := by
            by_cases hgt : v1 > topV R m1
            · exact absurd (hadd1.2.1 hgt).1 hc1eq
            · omega
          have hv2r : v2 = topV R m2 := by
            by_cases hgt : v2 > topV R m2
            · exact absurd (hadd2.2.1 hgt).1 hc2eq
            · omega
          have h10 : A ≤ U0 := mk_h10 (by omega)
          have h01 : B ≤ U0 := mk_h01 (by omega)
          have hcube := multilinear_cube_le_of_corners 0 A B 0 C U0 1 c1 1 c2 0 1
            (by omega) (by dsimp only [c1]; omega) (by omega) (by dsimp only [c2]; omega)
            (by omega) (by omega)
            (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
          simp only [Int.mul_zero, Int.one_mul, Int.mul_one, Int.zero_add, Int.add_zero] at hcube
          change c2 * A + c1 * B + C ≤ c1 * c2 * U0
          have : c1 * B = B * c1 := Int.mul_comm c1 B
          omega
    · -- v1 = topV P'' m1, v2 ≠ topV P'' m2 -> B = 0 and C = 0!
      have hB0 : B = 0 := by
        have hm2c : m2 = 1 ∨ m2 = 2 ∨ m2 = 3 := by unfold grid at hg2; omega
        dsimp only [B]; unfold mech12_13; dsimp only
        rcases hm2c with rfl | rfl | rfl <;> simp [h2top]
      have hC0 : C = 0 := by
        dsimp only [C]; split
        · rename_i h; rcases h with ⟨_, rfl, rfl⟩; unfold mech12_13; dsimp only; simp [h2top]
        · rfl
      have h2eq : topV P'' m2 = topV R m2 := by omega
      have hA : A ≤ U0 := single_channel_bound R P'' m v m1 v1 hgm hg1
        (fun c hc => if h2 : c = m2 then (by rw [h2]; exact h2eq) else topV_eq_of_ch_eq R P'' c (hch3 c hc h2))
        (ch_opt_of_add1 R P'' m1 v1 ⟨hg1.2.2.1, hg1.2.2.2⟩ hch1)
      have hc2_nn : 0 ≤ c2 := by dsimp only [c2]; omega
      have hc1_ge1 : 1 ≤ c1 := by dsimp only [c1]; omega
      have hm1 := Int.mul_le_mul_of_nonneg_left hA hc2_nn
      have hm2 : c2 * U0 ≤ c1 * c2 * U0 := by
        have h2 := Int.mul_le_mul_of_nonneg_right hc1_ge1 (Int.mul_nonneg hc2_nn hU0)
        simp only [Int.one_mul, ← Int.mul_assoc] at h2; exact h2
      change c2 * A + c1 * B + C ≤ c1 * c2 * U0
      rw [hB0, hC0]; simp only [Int.mul_zero, Int.add_zero]; exact Int.le_trans hm1 hm2
  · -- v1 ≠ topV P'' m1 -> A = 0 and C = 0!
    have hA0 : A = 0 := by
      have hm1c : m1 = 1 ∨ m1 = 2 ∨ m1 = 3 := by unfold grid at hg1; omega
      dsimp only [A]; unfold mech12_13; dsimp only
      rcases hm1c with rfl | rfl | rfl <;> simp [h1top]
    have hC0 : C = 0 := by
      dsimp only [C]; split
      · rename_i h; rcases h with ⟨_, rfl, rfl⟩; unfold mech12_13; dsimp only; simp [h1top]
      · rfl
    have h1eq : topV P'' m1 = topV R m1 := by omega
    have hB : B ≤ U0 := single_channel_bound R P'' m v m2 v2 hgm hg2
      (fun c hc => if h1 : c = m1 then (by rw [h1]; exact h1eq) else topV_eq_of_ch_eq R P'' c (hch3 c h1 hc))
      (ch_opt_of_add1 R P'' m2 v2 ⟨hg2.2.2.1, hg2.2.2.2⟩ hch2)
    have hc1_nn : 0 ≤ c1 := by dsimp only [c1]; omega
    have hc2_ge1 : 1 ≤ c2 := by dsimp only [c2]; omega
    have hm1 := Int.mul_le_mul_of_nonneg_left hB hc1_nn
    have hm2 : c1 * U0 ≤ c1 * c2 * U0 := by
      have h3 := Int.mul_le_mul_of_nonneg_left (Int.mul_le_mul_of_nonneg_right hc2_ge1 hU0) hc1_nn
      simp only [Int.one_mul, ← Int.mul_assoc] at h3; exact h3
    change c2 * A + c1 * B + C ≤ c1 * c2 * U0
    rw [hA0, hC0]; simp only [Int.mul_zero, Int.zero_add, Int.add_zero]; exact Int.le_trans hm1 hm2

-- Clean deviation-to-rem1 helpers (zero simp warnings!)
theorem dev1_eq (P P' : Prof) (m v m' v' : Nat) (hp : P m v ≥ 1) (hdev : IsDev1 P m v m' v' P') (x y : Nat) :
    P' x y = rem1 P m v x y + ind m' v' x y := by
  have h := hdev x y
  unfold rem1 ind at h ⊢
  by_cases h1 : x = m ∧ y = v
  · rcases h1 with ⟨rfl, rfl⟩; simp only [and_self, ↓reduceIte] at h ⊢; omega
  · simp only [h1, ↓reduceIte] at h ⊢; omega

theorem dev2_eq (P P'' : Prof) (m v m1 v1 m2 v2 : Nat) (hp : P m v ≥ 1)
    (hdev : IsDev2 P m v m1 v1 m2 v2 P'') (x y : Nat) :
    P'' x y = rem1 P m v x y + ind m1 v1 x y + ind m2 v2 x y := by
  have h := hdev x y
  unfold rem1 ind at h ⊢
  by_cases h1 : x = m ∧ y = v
  · rcases h1 with ⟨rfl, rfl⟩; simp only [and_self, ↓reduceIte] at h ⊢; omega
  · simp only [h1, ↓reduceIte] at h ⊢; omega

theorem ind_same_ch (m v y : Nat) : ind m v m y = (if y = v then 1 else 0) := by
  unfold ind
  by_cases h : y = v
  · subst h; simp
  · simp [h]

theorem ind_diff_ch (m v c y : Nat) (hc : c ≠ m) : ind m v c y = 0 := by
  unfold ind
  simp [hc]

/-- Complete proof that `mech12_13` satisfies ALL 13 axioms of the shared `Axioms` bundle! -/
theorem mech12_13_axioms : Axioms mech12_13 where
  hD := by decide
  supp := by
    intro P m v h0
    have hbad : ∀ c, m = c → v = topV P c → topV P c > 0 → False := by
      intro c hc hv hpos; subst hc; have := topV_pos_mem P m hpos; rw [← hv] at this; omega
    unfold mech12_13; dsimp only
    constructor
    · by_cases h1 : m = 1 ∧ v = topV P 1 ∧ topV P 1 > 0
      · exact absurd h1.2.2 (fun hp => hbad 1 h1.1 h1.2.1 hp)
      · by_cases h2 : m = 2 ∧ v = topV P 2 ∧ topV P 2 > 0
        · exact absurd h2.2.2 (fun hp => hbad 2 h2.1 h2.2.1 hp)
        · by_cases h3 : m = 3 ∧ v = topV P 3 ∧ topV P 3 > 0
          · exact absurd h3.2.2 (fun hp => hbad 3 h3.1 h3.2.1 hp)
          · simp [h1, h2, h3]
    · by_cases h1 : m = 1 ∧ v = topV P 1 ∧ topV P 1 > 0
      · exact absurd h1.2.2 (fun hp => hbad 1 h1.1 h1.2.1 hp)
      · by_cases h2 : m = 2 ∧ v = topV P 2 ∧ topV P 2 > 0
        · exact absurd h2.2.2 (fun hp => hbad 2 h2.1 h2.2.1 hp)
        · by_cases h3 : m = 3 ∧ v = topV P 3 ∧ topV P 3 > 0
          · exact absurd h3.2.2 (fun hp => hbad 3 h3.1 h3.2.1 hp)
          · simp [h1, h2, h3]
  ysupp := by
    intro P a b h0
    unfold mech12_13; dsimp only
    split
    · rename_i h; rcases h with ⟨rfl, rfl, ha, hb⟩
      rcases h0 with h1 | h2
      · have := topV_pos_mem P 1 ha; omega
      · have := topV_pos_mem P 2 hb; omega
    · rfl
  xnn := by
    intro P m v
    have hloc := state_local_ok (topV_le3 P 1) (topV_le3 P 2) (topV_le3 P 3)
    unfold mech12_13; dsimp only; repeat' split <;> omega
  ynn := by
    intro P a b
    have hloc := state_local_ok (topV_le3 P 1) (topV_le3 P 2) (topV_le3 P 3)
    unfold mech12_13; dsimp only; split <;> omega
  feas := by
    intro P
    have hloc := state_local_ok (topV_le3 P 1) (topV_le3 P 2) (topV_le3 P 3)
    rw [mech_sumX1, mech_sumX2, mech_sumX3, mech_sumY]; dsimp only [mech12_13]; omega
  yA := by
    intro P a
    have hloc := state_local_ok (topV_le3 P 1) (topV_le3 P 2) (topV_le3 P 3)
    have hz := zero_support_facts (topV_le3 P 1) (topV_le3 P 2) (topV_le3 P 3)
    have hb := topV_le3 P 2
    unfold sumV mech12_13; dsimp only
    by_cases ha : a = topV P 1 ∧ topV P 1 > 0
    · have hcb : topV P 2 = 0 ∨ topV P 2 = 1 ∨ topV P 2 = 2 ∨ topV P 2 = 3 := by omega
      rcases hcb with h | h | h | h
      · have h0 := hz.2.1 h; rw [h] at h0 hloc ⊢; simp [ha.1, ha.2]; omega
      · rw [h] at hloc ⊢; simp [ha.1, ha.2]; omega
      · rw [h] at hloc ⊢; simp [ha.1, ha.2]; omega
      · rw [h] at hloc ⊢; simp [ha.1, ha.2]; omega
    · simp only [ha]; omega
  yB := by
    intro P b
    have hloc := state_local_ok (topV_le3 P 1) (topV_le3 P 2) (topV_le3 P 3)
    have hz := zero_support_facts (topV_le3 P 1) (topV_le3 P 2) (topV_le3 P 3)
    have ha := topV_le3 P 1
    unfold sumV mech12_13; dsimp only
    by_cases hb : b = topV P 2 ∧ topV P 2 > 0
    · have hca : topV P 1 = 0 ∨ topV P 1 = 1 ∨ topV P 1 = 2 ∨ topV P 1 = 3 := by omega
      rcases hca with h | h | h | h
      · have h0 := hz.1 h; rw [h] at h0 hloc ⊢; simp [hb.1, hb.2]; omega
      · rw [h] at hloc ⊢; simp [hb.1, hb.2]; omega
      · rw [h] at hloc ⊢; simp [hb.1, hb.2]; omega
      · rw [h] at hloc ⊢; simp [hb.1, hb.2]; omega
    · simp only [hb, and_false, ↓reduceIte]; omega
  npt := by
    intro P m v
    have hloc := state_local_ok (topV_le3 P 1) (topV_le3 P 2) (topV_le3 P 3)
    have hni := state_npt_ir_ok (topV_le3 P 1) (topV_le3 P 2) (topV_le3 P 3)
    unfold mech12_13; dsimp only
    repeat' split
    · exact (hni.1 (secondV P 1) (secondV_le_topV P 1) (by omega)).1
    · exact Int.mul_nonneg (by omega) (by omega)
    · exact (hni.2.1 (secondV P 2) (secondV_le_topV P 2) (by omega)).1
    · exact Int.mul_nonneg (by omega) (by omega)
    · exact (hni.2.2 (secondV P 3) (secondV_le_topV P 3) (by omega)).1
    · exact Int.mul_nonneg (by omega) (by omega)
    · omega
  ir := by
    intro P m v
    have hni := state_npt_ir_ok (topV_le3 P 1) (topV_le3 P 2) (topV_le3 P 3)
    unfold mech12_13; dsimp only
    by_cases h1 : m = 1 ∧ v = topV P 1 ∧ topV P 1 > 0
    · simp only [h1, and_self, ↓reduceIte]
      split
      · exact (hni.1 (secondV P 1) (secondV_le_topV P 1) h1.2.2).2
      · omega
    · by_cases h2 : m = 2 ∧ v = topV P 2 ∧ topV P 2 > 0
      · have h21 : (2 : Nat) ≠ 1 := by decide
        simp only [h2, h21, false_and, and_self, ↓reduceIte]
        split
        · exact (hni.2.1 (secondV P 2) (secondV_le_topV P 2) h2.2.2).2
        · omega
      · by_cases h3 : m = 3 ∧ v = topV P 3 ∧ topV P 3 > 0
        · have h31 : (3 : Nat) ≠ 1 := by decide
          have h32 : (3 : Nat) ≠ 2 := by decide
          simp only [h3, h31, h32, false_and, and_self, ↓reduceIte]
          split
          · exact (hni.2.2 (secondV P 3) (secondV_le_topV P 3) h3.2.2).2
          · omega
        · simp only [h1, h2, h3, ↓reduceIte]; omega
  dsic := by
    intro P P' m v m' v' hgm hgm' hp hdev
    let R := rem1 P m v
    have hch : ∀ y, P' m' y = R m' y + (if y = v' then 1 else 0) := fun y => by
      rw [dev1_eq P P' m v m' v' hp hdev m' y, ind_same_ch]
    have hoth : ∀ c, c ≠ m' → topV P' c = topV R c := fun c hc =>
      topV_eq_of_ch_eq R P' c (fun y => by dsimp only [R]; rw [dev1_eq P P' m v m' v' hp hdev c y, ind_diff_ch m' v' c y hc]; omega)
    have h1 := single_channel_bound R P' m v m' v' hgm hgm' hoth (ch_opt_of_add1 R P' m' v' ⟨hgm'.2.2.1, hgm'.2.2.2⟩ hch)
    have hc' : P' m' v' ≥ 1 := by have := hch v'; simp at this; omega
    have hnn := uTrue_nonneg (topV_le3 R 1) (topV_le3 R 2) (topV_le3 R 3) ⟨hgm.1, hgm.2.1⟩ ⟨hgm.2.2.1, hgm.2.2.2⟩
    have hsc : covv m' m v * mech12_13.X P' m' v' - mech12_13.Pay P' m' v' ≤
               (P' m' v' : Int) * uTrueOf (topV R 1) (topV R 2) (topV R 3) m v := by
      have hm := Int.mul_le_mul_of_nonneg_right (show (1 : Int) ≤ (P' m' v' : Int) by omega) hnn
      simp only [Int.one_mul] at hm; exact Int.le_trans h1 hm
    exact scale_by_truthful P m v hgm hp (P' m' v' : Int) _ (by omega) hsc
  fnpSame := by
    intro P P'' m v m1 v1 hgm hg1 hp hdev
    let R := rem1 P m v
    have hch : ∀ y, P'' m1 y = R m1 y + (if y = v1 then 2 else 0) := fun y => by
      dsimp only [R]; rw [dev2_eq P P'' m v m1 v1 m1 v1 hp hdev m1 y, ind_same_ch]
      by_cases hy : y = v1 <;> simp [hy] <;> omega
    have hoth : ∀ c, c ≠ m1 → topV P'' c = topV R c := fun c hc =>
      topV_eq_of_ch_eq R P'' c (fun y => by dsimp only [R]; rw [dev2_eq P P'' m v m1 v1 m1 v1 hp hdev c y, ind_diff_ch m1 v1 c y hc]; omega)
    have hadd := topV_add2_same R P'' m1 v1 ⟨hg1.2.2.1, hg1.2.2.2⟩ hch
    have hc1_ge2 : P'' m1 v1 ≥ 2 := hadd.2
    have hopt : (v1 = topV P'' m1 ∧
        ((P'' m1 v1 = 1 ∧ (v1, (1 : Int), 1, secondV P'' m1) ∈ cornerOpts (topV R m1)) ∨
         (P'' m1 v1 ≠ 1 ∧ (v1, (1 : Int), 2, v1) ∈ cornerOpts (topV R m1)))) ∨
        v1 ≠ topV P'' m1 := by
      have hr := topV_le3 R m1
      by_cases hgt : v1 > topV R m1
      · left; refine ⟨by omega, Or.inr ⟨by omega, mem_cornerOpts_strict_tie (topV R m1) v1 hr hg1.2.2.2 hgt⟩⟩
      · by_cases heq : v1 = topV R m1
        · left; refine ⟨by omega, Or.inr ⟨by omega, by rw [heq]; exact mem_cornerOpts_tie (topV R m1) hr (by have := hg1.2.2.1; omega)⟩⟩
        · right; omega
    have h1 := single_channel_bound R P'' m v m1 v1 hgm hg1 hoth hopt
    have hnn := uTrue_nonneg (topV_le3 R 1) (topV_le3 R 2) (topV_le3 R 3) ⟨hgm.1, hgm.2.1⟩ ⟨hgm.2.2.1, hgm.2.2.2⟩
    have hsc : 2 * covv m1 m v * mech12_13.X P'' m1 v1 - 2 * mech12_13.Pay P'' m1 v1 ≤
               (P'' m1 v1 : Int) * uTrueOf (topV R 1) (topV R 2) (topV R 3) m v := by
      have h2 := Int.mul_le_mul_of_nonneg_left h1 (by omega : (0 : Int) ≤ 2)
      have hm := Int.mul_le_mul_of_nonneg_right (show (2 : Int) ≤ (P'' m1 v1 : Int) by omega) hnn
      have heq : 2 * covv m1 m v * mech12_13.X P'' m1 v1 - 2 * mech12_13.Pay P'' m1 v1 =
                 2 * (covv m1 m v * mech12_13.X P'' m1 v1 - mech12_13.Pay P'' m1 v1) := by
        rw [Int.mul_sub, Int.mul_assoc]
      omega
    exact scale_by_truthful P m v hgm hp (P'' m1 v1 : Int) _ (by omega) hsc
  fnpDiff := by
    intro P P'' m v m1 v1 m2 v2 hgm hg1 hg2 hp hne hdev
    let R := rem1 P m v
    by_cases hm_eq : m1 = m2
    · -- Same channel, v1 ≠ v2: at most one of v1, v2 equals topV P'' m1!
      subst hm_eq
      have hv_ne : v1 ≠ v2 := fun h => hne ⟨rfl, h⟩
      have hch : ∀ y, P'' m1 y = R m1 y + (if y = v1 then 1 else 0) + (if y = v2 then 1 else 0) := fun y => by
        rw [dev2_eq P P'' m v m1 v1 m1 v2 hp hdev m1 y, ind_same_ch, ind_same_ch]
      have hoth : ∀ c, c ≠ m1 → topV P'' c = topV R c := fun c hc =>
        topV_eq_of_ch_eq R P'' c (fun y => by dsimp only [R]; rw [dev2_eq P P'' m v m1 v1 m1 v2 hp hdev c y, ind_diff_ch m1 v1 c y hc, ind_diff_ch m1 v2 c y hc]; omega)
      have hadd := topV_add2_diff R P'' m1 v1 v2 ⟨hg1.2.2.1, hg1.2.2.2⟩ ⟨hg2.2.2.1, hg2.2.2.2⟩ hv_ne hch
      have hc1 : P'' m1 v1 ≥ 1 := by have := hch v1; simp [hv_ne] at this; omega
      have hc2 : P'' m1 v2 ≥ 1 := by have := hch v2; simp [Ne.symm hv_ne] at this; omega
      have hnn := uTrue_nonneg (topV_le3 R 1) (topV_le3 R 2) (topV_le3 R 3) ⟨hgm.1, hgm.2.1⟩ ⟨hgm.2.2.1, hgm.2.2.2⟩
      have hr := topV_le3 R m1
      -- Helper to close when one side is zero
      have hif0 : (if m = 3 ∧ m1 = 1 ∧ m1 = 2 then (v : Int) * mech12_13.Y P'' v1 v2 else 0) = 0 := by
        split <;> omega
      have hbound :
          (P'' m1 v2 : Int) * covv m1 m v * mech12_13.X P'' m1 v1 +
          (P'' m1 v1 : Int) * covv m1 m v * mech12_13.X P'' m1 v2 +
          (if m = 3 ∧ m1 = 1 ∧ m1 = 2 then (v : Int) * mech12_13.Y P'' v1 v2 else 0) -
          ((P'' m1 v2 : Int) * mech12_13.Pay P'' m1 v1 + (P'' m1 v1 : Int) * mech12_13.Pay P'' m1 v2) ≤
          ((P'' m1 v1 : Int) * (P'' m1 v2 : Int)) * uTrueOf (topV R 1) (topV R 2) (topV R 3) m v := by
        rw [hif0]
        by_cases h1t : v1 = topV P'' m1
        · have h2nt : v2 ≠ topV P'' m1 := by omega
          have hx2 : mech12_13.X P'' m1 v2 = 0 ∧ mech12_13.Pay P'' m1 v2 = 0 := by
            have hm1c : m1 = 1 ∨ m1 = 2 ∨ m1 = 3 := by unfold grid at hg1; omega
            unfold mech12_13; dsimp only; rcases hm1c with rfl | rfl | rfl <;> simp [h2nt]
          have hopt1 : (v1 = topV P'' m1 ∧
              ((P'' m1 v1 = 1 ∧ (v1, (1 : Int), 1, secondV P'' m1) ∈ cornerOpts (topV R m1)) ∨
               (P'' m1 v1 ≠ 1 ∧ (v1, (1 : Int), 2, v1) ∈ cornerOpts (topV R m1)))) ∨
              v1 ≠ topV P'' m1 := by
            by_cases hgt : v1 > topV R m1
            · have hv12 : v1 > v2 := by omega
              have hs := hadd.2.1 hv12 hgt
              left; exact ⟨h1t, Or.inl ⟨hs.1, mem_cornerOpts_strict_uniq (topV R m1) v1 (secondV P'' m1) hr hg1.2.2.2 hgt hs.2.1 hs.2.2⟩⟩
            · have heq : v1 = topV R m1 := by omega
              have hge2 := hadd.2.2.2.1 heq
              left; exact ⟨h1t, Or.inr ⟨by omega, by rw [heq]; exact mem_cornerOpts_tie (topV R m1) hr (by omega)⟩⟩
          have hb1 := single_channel_bound R P'' m v m1 v1 hgm hg1 hoth hopt1
          rw [hx2.1, hx2.2]
          have hmul := Int.mul_le_mul_of_nonneg_left hb1 (by omega : (0 : Int) ≤ (P'' m1 v2 : Int))
          have hsc2 : (P'' m1 v2 : Int) * uTrueOf (topV R 1) (topV R 2) (topV R 3) m v ≤
                      ((P'' m1 v1 : Int) * (P'' m1 v2 : Int)) * uTrueOf (topV R 1) (topV R 2) (topV R 3) m v := by
            have h := Int.mul_le_mul_of_nonneg_right (show (1 : Int) ≤ (P'' m1 v1 : Int) by omega) (Int.mul_nonneg (by omega : (0 : Int) ≤ (P'' m1 v2 : Int)) hnn)
            simp only [Int.one_mul, ← Int.mul_assoc] at h; exact h
          have heqL : (P'' m1 v2 : Int) * covv m1 m v * mech12_13.X P'' m1 v1 + (P'' m1 v1 : Int) * covv m1 m v * 0 + 0 -
              ((P'' m1 v2 : Int) * mech12_13.Pay P'' m1 v1 + (P'' m1 v1 : Int) * 0) =
              (P'' m1 v2 : Int) * (covv m1 m v * mech12_13.X P'' m1 v1 - mech12_13.Pay P'' m1 v1) := by
            rw [Int.mul_sub, Int.mul_assoc]; simp only [Int.mul_zero, Int.add_zero]
          rw [heqL]; exact Int.le_trans hmul hsc2
        · have hx1 : mech12_13.X P'' m1 v1 = 0 ∧ mech12_13.Pay P'' m1 v1 = 0 := by
            have hm1c : m1 = 1 ∨ m1 = 2 ∨ m1 = 3 := by unfold grid at hg1; omega
            unfold mech12_13; dsimp only; rcases hm1c with rfl | rfl | rfl <;> simp [h1t]
          have hopt2 : (v2 = topV P'' m1 ∧
              ((P'' m1 v2 = 1 ∧ (v2, (1 : Int), 1, secondV P'' m1) ∈ cornerOpts (topV R m1)) ∨
               (P'' m1 v2 ≠ 1 ∧ (v2, (1 : Int), 2, v2) ∈ cornerOpts (topV R m1)))) ∨
              v2 ≠ topV P'' m1 := by
            by_cases h2t : v2 = topV P'' m1
            · by_cases hgt : v2 > topV R m1
              · have hv21 : v2 > v1 := by omega
                have hs := hadd.2.2.1 hv21 hgt
                left; exact ⟨h2t, Or.inl ⟨hs.1, mem_cornerOpts_strict_uniq (topV R m1) v2 (secondV P'' m1) hr hg2.2.2.2 hgt hs.2.1 hs.2.2⟩⟩
              · have heq : v2 = topV R m1 := by omega
                have hge2 := hadd.2.2.2.2 heq
                left; exact ⟨h2t, Or.inr ⟨by omega, by rw [heq]; exact mem_cornerOpts_tie (topV R m1) hr (by omega)⟩⟩
            · right; exact h2t
          have hb2 := single_channel_bound R P'' m v m1 v2 hgm hg2 hoth hopt2
          rw [hx1.1, hx1.2]
          have hmul := Int.mul_le_mul_of_nonneg_left hb2 (by omega : (0 : Int) ≤ (P'' m1 v1 : Int))
          have hsc2 : (P'' m1 v1 : Int) * uTrueOf (topV R 1) (topV R 2) (topV R 3) m v ≤
                      ((P'' m1 v1 : Int) * (P'' m1 v2 : Int)) * uTrueOf (topV R 1) (topV R 2) (topV R 3) m v := by
            have h := Int.mul_le_mul_of_nonneg_left (Int.mul_le_mul_of_nonneg_right (show (1 : Int) ≤ (P'' m1 v2 : Int) by omega) hnn) (by omega : (0 : Int) ≤ (P'' m1 v1 : Int))
            simp only [Int.one_mul, ← Int.mul_assoc] at h; exact h
          have heqL : (P'' m1 v2 : Int) * covv m1 m v * 0 + (P'' m1 v1 : Int) * covv m1 m v * mech12_13.X P'' m1 v2 + 0 -
              ((P'' m1 v2 : Int) * 0 + (P'' m1 v1 : Int) * mech12_13.Pay P'' m1 v2) =
              (P'' m1 v1 : Int) * (covv m1 m v * mech12_13.X P'' m1 v2 - mech12_13.Pay P'' m1 v2) := by
            simp only [Int.mul_zero, Int.zero_add, Int.add_zero]; rw [Int.mul_sub, Int.mul_assoc]
          rw [heqL]; exact Int.le_trans hmul hsc2
      have hmul_pos : (P'' m1 v1 : Int) * (P'' m1 v2 : Int) ≥ 1 := by
        have := Int.mul_le_mul_of_nonneg_left (show (1 : Int) ≤ (P'' m1 v2 : Int) by omega) (by omega : (0 : Int) ≤ (P'' m1 v1 : Int)); omega
      have hres := scale_by_truthful P m v hgm hp ((P'' m1 v1 : Int) * (P'' m1 v2 : Int)) _ hmul_pos hbound
      rw [Int.mul_assoc] at hres ⊢; exact hres
    · -- Distinct channels m1 ≠ m2: invoke two_channel_bound!
      have hch1 : ∀ y, P'' m1 y = R m1 y + (if y = v1 then 1 else 0) := fun y => by
        dsimp only [R]; rw [dev2_eq P P'' m v m1 v1 m2 v2 hp hdev m1 y, ind_same_ch, ind_diff_ch m2 v2 m1 y hm_eq]; omega
      have hch2 : ∀ y, P'' m2 y = R m2 y + (if y = v2 then 1 else 0) := fun y => by
        dsimp only [R]; rw [dev2_eq P P'' m v m1 v1 m2 v2 hp hdev m2 y, ind_diff_ch m1 v1 m2 y (Ne.symm hm_eq), ind_same_ch]; omega
      have hch3 : ∀ c, c ≠ m1 → c ≠ m2 → ∀ y, P'' c y = R c y := fun c h1 h2 y => by
        dsimp only [R]; rw [dev2_eq P P'' m v m1 v1 m2 v2 hp hdev c y, ind_diff_ch m1 v1 c y h1, ind_diff_ch m2 v2 c y h2]; omega
      have htb := two_channel_bound R P'' m v m1 v1 m2 v2 hgm hg1 hg2 hm_eq hch1 hch2 hch3
      have hc1 : P'' m1 v1 ≥ 1 := by have := hch1 v1; simp at this; omega
      have hc2 : P'' m2 v2 ≥ 1 := by have := hch2 v2; simp at this; omega
      have hmul_pos : (P'' m1 v1 : Int) * (P'' m2 v2 : Int) ≥ 1 := by
        have := Int.mul_le_mul_of_nonneg_left (show (1 : Int) ≤ (P'' m2 v2 : Int) by omega) (by omega : (0 : Int) ≤ (P'' m1 v1 : Int)); omega
      have heqR :
          (P'' m2 v2 : Int) * covv m1 m v * mech12_13.X P'' m1 v1 +
          (P'' m1 v1 : Int) * covv m2 m v * mech12_13.X P'' m2 v2 +
          (if m = 3 ∧ m1 = 1 ∧ m2 = 2 then (v : Int) * mech12_13.Y P'' v1 v2 else 0) -
          ((P'' m2 v2 : Int) * mech12_13.Pay P'' m1 v1 + (P'' m1 v1 : Int) * mech12_13.Pay P'' m2 v2) =
          (P'' m2 v2 : Int) * (covv m1 m v * mech12_13.X P'' m1 v1 - mech12_13.Pay P'' m1 v1) +
          (P'' m1 v1 : Int) * (covv m2 m v * mech12_13.X P'' m2 v2 - mech12_13.Pay P'' m2 v2) +
          (if m = 3 ∧ m1 = 1 ∧ m2 = 2 then (v : Int) * mech12_13.Y P'' v1 v2 else 0) := by
        rw [Int.mul_sub, Int.mul_sub, Int.mul_assoc, Int.mul_assoc]; omega
      rw [heqR]
      have hres := scale_by_truthful P m v hgm hp ((P'' m1 v1 : Int) * (P'' m2 v2 : Int)) _ hmul_pos htb
      simpa only [Int.mul_assoc] using hres

/-- Universal lower bound: `mech12_13` achieves efficiency >= 12/13 on EVERY profile `P` (all sizes n >= 1)! -/
theorem lb_half :
    Axioms mech12_13 ∧
    (∀ P : Prof, 1 ≤ size P → 13 * W mech12_13 P ≥ 12 * opt P * mech12_13.D) := by
  refine ⟨mech12_13_axioms, fun P hsz => ?_⟩
  have hloc := state_local_ok (topV_le3 P 1) (topV_le3 P 2) (topV_le3 P 3)
  rw [mech_W_eq, opt_eq_optM2]
  dsimp only [mech12_13]
  rcases hloc.2.2.2.2.2 with h0 | hok
  · exfalso
    unfold optM2 at h0
    have ha : topV P 1 = 0 := by split at h0 <;> omega
    have hb : topV P 2 = 0 := by split at h0 <;> omega
    have hg : topV P 3 = 0 := by split at h0 <;> omega
    have hz : ∀ c v, 1 ≤ v → v ≤ 3 → topV P c = 0 → P c v = 0 := by
      intro c v h1 h3 ht
      by_cases hp : P c v > 0
      · have := topV_ge_of_pos P c v h1 h3 hp; omega
      · omega
    have h11 := hz 1 1 (by omega) (by omega) ha; have h12 := hz 1 2 (by omega) (by omega) ha; have h13 := hz 1 3 (by omega) (by omega) ha
    have h21 := hz 2 1 (by omega) (by omega) hb; have h22 := hz 2 2 (by omega) (by omega) hb; have h23 := hz 2 3 (by omega) (by omega) hb
    have h31 := hz 3 1 (by omega) (by omega) hg; have h32 := hz 3 2 (by omega) (by omega) hg; have h33 := hz 3 3 (by omega) (by omega) hg
    unfold size at hsz; omega
  · exact hok

-- ============================================================================
-- 4. UNIFIED PINCH #2 THEOREM: ONE `RandMech`, ONE `Axioms`, BOTH HALVES SEALED
-- ============================================================================

theorem pinch_12_13 :
    (Axioms mech12_13 ∧ (∀ P : Prof, 1 ≤ size P → 13 * W mech12_13 P ≥ 12 * opt P * mech12_13.D)) ∧
    (∀ N : Nat, N ≥ 3 → ∀ M : RandMech, Axioms M →
      ∃ P : Prof, 2 ≤ size P ∧ size P ≤ N ∧ EffLeU M N P) ∧
    (∀ epsNum epsDen : Int, epsNum > 0 → epsDen > 0 →
      ∃ N : Nat, N ≥ 3 ∧ ∀ M : RandMech, Axioms M →
        ∃ P : Prof, 2 ≤ size P ∧ size P ≤ N ∧
          (13 * epsDen) * W M P ≤ (12 * epsDen + 13 * epsNum) * opt P * M.D) :=
  ⟨lb_half, fun N hN M hM => ub_half M hM N hN, ub_limit⟩


-- ============================================================================
-- 5. SHARED `FullMechanism` OVER `BidList` (n >= 2)
--    Explicitly declares m = 2, V = {1, 2, 3}, randomized allocations in [0, 1],
--    and NPT monetary payments `0 <= p_i <= v_i * x_i` (NOT payment-free!).
-- ============================================================================

inductive Bundle where
  | A : Bundle
  | B : Bundle
  | AB : Bundle
  deriving DecidableEq, Repr

def chOf : Bundle → Nat
  | Bundle.A  => 1
  | Bundle.B  => 2
  | Bundle.AB => 3

abbrev BidList := List (Bundle × Nat)

/-- Valid finite profile of `n >= 2` single-minded bidders over `{A, B, AB} × {1, 2, 3}`. -/
def validBidList (bs : BidList) : Prop :=
  bs.length ≥ 2 ∧ ∀ b ∈ bs, 1 ≤ b.2 ∧ b.2 ≤ 3

/-- Exact multiplicity histogram `BidList → Prof` mapping arbitrary bid lists into channel-value counts. -/
def countBids (bs : BidList) : Prof :=
  fun m v => (bs.filter (fun b => decide (chOf b.1 = m ∧ b.2 = v))).length

/-- Canonical list realization `Prof → BidList` (exact right-inverse of `countBids`). -/
def toBidList (P : Prof) : BidList :=
  List.replicate (P 1 1) (Bundle.A, 1) ++
  List.replicate (P 1 2) (Bundle.A, 2) ++
  List.replicate (P 1 3) (Bundle.A, 3) ++
  List.replicate (P 2 1) (Bundle.B, 1) ++
  List.replicate (P 2 2) (Bundle.B, 2) ++
  List.replicate (P 2 3) (Bundle.B, 3) ++
  List.replicate (P 3 1) (Bundle.AB, 1) ++
  List.replicate (P 3 2) (Bundle.AB, 2) ++
  List.replicate (P 3 3) (Bundle.AB, 3)

theorem filter_replicate_eq {α : Type} (p : α → Bool) (n : Nat) (x : α) :
    (List.replicate n x).filter p = if p x then List.replicate n x else [] := by
  induction n with
  | zero => simp
  | succ k ih =>
    simp only [List.replicate_succ, List.filter_cons]
    by_cases h : p x = true
    · simp [h, ih]
    · simp [h, ih]

theorem countBids_toBidList (P : Prof) (m v : Nat) (hm : 1 ≤ m ∧ m ≤ 3) (hv : 1 ≤ v ∧ v ≤ 3) :
    countBids (toBidList P) m v = P m v := by
  unfold countBids toBidList
  simp only [List.filter_append, List.length_append, filter_replicate_eq, chOf]
  have hmc : m = 1 ∨ m = 2 ∨ m = 3 := by omega
  have hvc : v = 1 ∨ v = 2 ∨ v = 3 := by omega
  rcases hmc with rfl | rfl | rfl <;> rcases hvc with rfl | rfl | rfl <;> simp

theorem length_toBidList (P : Prof) : (toBidList P).length = size P := by
  unfold toBidList size
  simp only [List.length_append, List.length_replicate]

theorem validBidList_toBidList (P : Prof) (hsz : size P ≥ 2) : validBidList (toBidList P) := by
  refine ⟨by rw [length_toBidList]; exact hsz, fun b hb => ?_⟩
  unfold toBidList at hb
  simp only [List.mem_append, List.mem_replicate] at hb
  rcases hb with (((((((⟨_, rfl⟩ | ⟨_, rfl⟩) | ⟨_, rfl⟩) | ⟨_, rfl⟩) | ⟨_, rfl⟩) | ⟨_, rfl⟩) | ⟨_, rfl⟩) | ⟨_, rfl⟩) | ⟨_, rfl⟩ <;> omega

theorem size_countBids_eq_length (bs : BidList) (hval : ∀ b ∈ bs, 1 ≤ b.2 ∧ b.2 ≤ 3) :
    size (countBids bs) = bs.length := by
  induction bs with
  | nil => unfold size countBids; rfl
  | cons b rest ih =>
    have hb := hval b (List.mem_cons_self ..)
    have hr := ih (fun x hx => hval x (List.mem_cons_of_mem _ hx))
    unfold size countBids at hr ⊢
    simp only [List.filter_cons, List.length_cons]
    rcases b with ⟨knd, val⟩
    have hv : val = 1 ∨ val = 2 ∨ val = 3 := by omega
    cases knd <;> rcases hv with rfl | rfl | rfl <;> (simp [chOf] at hr ⊢; omega)

/-- ONE shared mechanism class `FullMechanism` over arbitrary finite bid lists `BidList` (`n >= 2`),
    with randomized allocation probabilities in `[0, 1]` (scaled by `D > 0`) and explicit
    No-Positive-Transfer (NPT) monetary payments `0 <= Pay <= v * X` (NOT payment-free!). -/
structure FullMechanism where
  D   : Int
  hD  : D > 0
  X   : BidList → Nat → Nat → Int
  Pay : BidList → Nat → Nat → Int
  Y   : BidList → Nat → Nat → Int

def U_full (M : FullMechanism) (bs : BidList) (m v : Nat) : Int :=
  (v : Int) * M.X bs m v - M.Pay bs m v

def W_full (M : FullMechanism) (bs : BidList) : Int :=
  sumV (fun v => (v : Int) * M.X bs 1 v) +
  sumV (fun v => (v : Int) * M.X bs 2 v) +
  sumV (fun v => (v : Int) * M.X bs 3 v)

def opt_full (bs : BidList) : Int := opt (countBids bs)

/-- Universal Symmetry / Anonymity: outcomes depend only on the anonymous bid multiset `countBids bs`. -/
def IsSym (M : FullMechanism) : Prop :=
  ∀ bs1 bs2 : BidList,
    (∀ m v, 1 ≤ m → m ≤ 3 → 1 ≤ v → v ≤ 3 → countBids bs1 m v = countBids bs2 m v) →
    (∀ m v, M.X bs1 m v = M.X bs2 m v ∧ M.Pay bs1 m v = M.Pay bs2 m v) ∧
    (∀ a b, M.Y bs1 a b = M.Y bs2 a b)

/-- Universal Feasibility of randomized allocations on `BidList`. -/
def IsFeas (M : FullMechanism) : Prop :=
  (∀ bs m v, countBids bs m v = 0 → M.X bs m v = 0 ∧ M.Pay bs m v = 0) ∧
  (∀ bs a b, countBids bs 1 a = 0 ∨ countBids bs 2 b = 0 → M.Y bs a b = 0) ∧
  (∀ bs m v, 0 ≤ M.X bs m v) ∧
  (∀ bs a b, 0 ≤ M.Y bs a b) ∧
  (∀ bs, (sumV (M.X bs 1) + sumV (M.X bs 2) - sumV (fun a => sumV (M.Y bs a))) + sumV (M.X bs 3) ≤ M.D) ∧
  (∀ bs a, sumV (M.Y bs a) ≤ M.X bs 1 a) ∧
  (∀ bs b, sumV (fun a => M.Y bs a b) ≤ M.X bs 2 b)

/-- Universal No Positive Transfers (NPT): payments are non-negative (explicitly monetary, NOT payment-free). -/
def IsNPT (M : FullMechanism) : Prop :=
  ∀ bs m v, 0 ≤ M.Pay bs m v

/-- Universal Individual Rationality (IR): `Pay <= v * X` for every bidder type on every bid list. -/
def IsIR (M : FullMechanism) : Prop :=
  ∀ bs m v, M.Pay bs m v ≤ (v : Int) * M.X bs m v

/-- Universal Dominant-Strategy Incentive Compatibility (DSIC) on `BidList`. -/
def IsDSIC (M : FullMechanism) : Prop :=
  ∀ bs bs' m v m' v', grid m v → grid m' v' → countBids bs m v ≥ 1 →
    IsDev1 (countBids bs) m v m' v' (countBids bs') →
    (countBids bs' m' v' : Int) * U_full M bs m v ≥
    (countBids bs m v : Int) * (covv m' m v * M.X bs' m' v' - M.Pay bs' m' v')

/-- Universal False-Name-Proofness (FNP, all `1 -> 2` same-type and distinct-type Sybil splits) on `BidList`. -/
def IsFNP (M : FullMechanism) : Prop :=
  (∀ bs bs'' m v m1 v1, grid m v → grid m1 v1 → countBids bs m v ≥ 1 →
    IsDev2 (countBids bs) m v m1 v1 m1 v1 (countBids bs'') →
    (countBids bs'' m1 v1 : Int) * U_full M bs m v ≥
    (countBids bs m v : Int) * (2 * covv m1 m v * M.X bs'' m1 v1 - 2 * M.Pay bs'' m1 v1)) ∧
  (∀ bs bs'' m v m1 v1 m2 v2, grid m v → grid m1 v1 → grid m2 v2 → countBids bs m v ≥ 1 →
    ¬(m1 = m2 ∧ v1 = v2) →
    IsDev2 (countBids bs) m v m1 v1 m2 v2 (countBids bs'') →
    (countBids bs'' m1 v1 : Int) * (countBids bs'' m2 v2 : Int) * U_full M bs m v ≥
    (countBids bs m v : Int) *
      ((countBids bs'' m2 v2 : Int) * covv m1 m v * M.X bs'' m1 v1 +
       (countBids bs'' m1 v1 : Int) * covv m2 m v * M.X bs'' m2 v2 +
       (if m = 3 ∧ m1 = 1 ∧ m2 = 2 then (v : Int) * M.Y bs'' v1 v2 else 0) -
       ((countBids bs'' m2 v2 : Int) * M.Pay bs'' m1 v1 + (countBids bs'' m1 v1 : Int) * M.Pay bs'' m2 v2)))

/-- Exact finite-N Farkas ceiling numerator & denominator: `U(N) = (10 + 24 * 2^(N-3)) / (9 + 26 * 2^(N-3))`. -/
def U_num (N : Nat) : Int := 10 + 24 * (2 ^ (N - 3) : Int)
def U_den (N : Nat) : Int := 9 + 26 * (2 ^ (N - 3) : Int)

theorem finite_N_values_explicit :
    U_num 3 = 34 ∧ U_den 3 = 35 ∧
    U_num 4 = 58 ∧ U_den 4 = 61 ∧
    34 * 13 > 12 * 35 ∧
    58 * 13 > 12 * 61 := by
  decide

/-- The frozen 64-state D = 26 lottery instantiated as a `FullMechanism` over arbitrary `BidList`. -/
def d26FullMech : FullMechanism where
  D   := mech12_13.D
  hD  := mech12_13_axioms.hD
  X   := fun bs m v => mech12_13.X (countBids bs) m v
  Pay := fun bs m v => mech12_13.Pay (countBids bs) m v
  Y   := fun bs a b => mech12_13.Y (countBids bs) a b

theorem mech12_13_depends_only_grid (P1 P2 : Prof)
    (heq : ∀ m v, 1 ≤ m → m ≤ 3 → 1 ≤ v → v ≤ 3 → P1 m v = P2 m v) :
    (∀ m v, mech12_13.X P1 m v = mech12_13.X P2 m v ∧ mech12_13.Pay P1 m v = mech12_13.Pay P2 m v) ∧
    (∀ a b, mech12_13.Y P1 a b = mech12_13.Y P2 a b) := by
  have ht : ∀ c, 1 ≤ c → c ≤ 3 → topV P1 c = topV P2 c := fun c hc1 hc3 => by
    unfold topV; rw [heq c 3 hc1 hc3 (by omega) (by omega), heq c 2 hc1 hc3 (by omega) (by omega), heq c 1 hc1 hc3 (by omega) (by omega)]
  have hs : ∀ c, 1 ≤ c → c ≤ 3 → secondV P1 c = secondV P2 c := fun c hc1 hc3 => by
    unfold secondV; rw [heq c 3 hc1 hc3 (by omega) (by omega), heq c 2 hc1 hc3 (by omega) (by omega), heq c 1 hc1 hc3 (by omega) (by omega)]
  have ht1 := ht 1 (by omega) (by omega); have ht2 := ht 2 (by omega) (by omega); have ht3 := ht 3 (by omega) (by omega)
  have hs1 := hs 1 (by omega) (by omega); have hs2 := hs 2 (by omega) (by omega); have hs3 := hs 3 (by omega) (by omega)
  have hp1 : ∀ v, 1 ≤ v → v ≤ 3 → P1 1 v = P2 1 v := fun v h1 h3 => heq 1 v (by omega) (by omega) h1 h3
  have hp2 : ∀ v, 1 ≤ v → v ≤ 3 → P1 2 v = P2 2 v := fun v h1 h3 => heq 2 v (by omega) (by omega) h1 h3
  have hp3 : ∀ v, 1 ≤ v → v ≤ 3 → P1 3 v = P2 3 v := fun v h1 h3 => heq 3 v (by omega) (by omega) h1 h3
  have h1 := topV_le3 P2 1; have h2 := topV_le3 P2 2; have h3 := topV_le3 P2 3
  refine ⟨fun m v => ?_, fun a b => ?_⟩
  · unfold mech12_13; dsimp only; rw [ht1, ht2, ht3, hs1, hs2, hs3]
    refine ⟨rfl, ?_⟩
    by_cases c1 : m = 1 ∧ v = topV P2 1 ∧ topV P2 1 > 0
    · simp only [c1, and_self, ↓reduceIte]; rw [hp1 (topV P2 1) (by omega) h1]
    · by_cases c2 : m = 2 ∧ v = topV P2 2 ∧ topV P2 2 > 0
      · have h21 : (2 : Nat) ≠ 1 := by decide
        simp only [c2, h21, false_and, and_self, ↓reduceIte]; rw [hp2 (topV P2 2) (by omega) h2]
      · by_cases c3 : m = 3 ∧ v = topV P2 3 ∧ topV P2 3 > 0
        · have h31 : (3 : Nat) ≠ 1 := by decide
          have h32 : (3 : Nat) ≠ 2 := by decide
          simp only [c3, h31, h32, false_and, and_self, ↓reduceIte]; rw [hp3 (topV P2 3) (by omega) h3]
        · simp only [c1, c2, c3, ↓reduceIte]
  · unfold mech12_13; dsimp only; rw [ht1, ht2, ht3]

/--
  THEOREM 1 — `d26_mech_universal_sound`:
  The 64-state D = 26 lottery `d26FullMech` inhabits `FullMechanism` and satisfies universal
  `IsSym`, `IsFeas`, `IsNPT`, `IsIR`, `IsDSIC`, `IsFNP`, AND `13 * E[W] >= 12 * OPT * D`
  for EVERY bidder count `n >= 2` and EVERY valid profile `bs` in `({A, B, AB} × {1, 2, 3})^n`!
-/
theorem d26_mech_universal_sound :
    IsSym d26FullMech ∧
    IsFeas d26FullMech ∧
    IsNPT d26FullMech ∧
    IsIR d26FullMech ∧
    IsDSIC d26FullMech ∧
    IsFNP d26FullMech ∧
    (∀ bs : BidList, validBidList bs →
      13 * W_full d26FullMech bs ≥ 12 * opt_full bs * d26FullMech.D) := by
  have hA := mech12_13_axioms
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro bs1 bs2 heq; exact mech12_13_depends_only_grid (countBids bs1) (countBids bs2) heq
  · exact ⟨fun bs m v h0 => hA.supp (countBids bs) m v h0,
           fun bs a b h0 => hA.ysupp (countBids bs) a b h0,
           fun bs m v => hA.xnn (countBids bs) m v,
           fun bs a b => hA.ynn (countBids bs) a b,
           fun bs => hA.feas (countBids bs),
           fun bs a => hA.yA (countBids bs) a,
           fun bs b => hA.yB (countBids bs) b⟩
  · intro bs m v; exact hA.npt (countBids bs) m v
  · intro bs m v; exact hA.ir (countBids bs) m v
  · intro bs bs' m v m' v' hgm hgm' hp hdev; exact hA.dsic (countBids bs) (countBids bs') m v m' v' hgm hgm' hp hdev
  · exact ⟨fun bs bs'' m v m1 v1 hgm hg1 hp hdev =>
             hA.fnpSame (countBids bs) (countBids bs'') m v m1 v1 hgm hg1 hp hdev,
           fun bs bs'' m v m1 v1 m2 v2 hgm hg1 hg2 hp hne hdev =>
             hA.fnpDiff (countBids bs) (countBids bs'') m v m1 v1 m2 v2 hgm hg1 hg2 hp hne hdev⟩
  · intro bs hval
    have hsz : size (countBids bs) ≥ 1 := by rw [size_countBids_eq_length bs hval.2]; have := hval.1; omega
    exact lb_half.2 (countBids bs) hsz

/-- Lift any `FullMechanism` obeying the universal axioms to a `RandMech` obeying `Axioms`. -/
def fullToRand (M : FullMechanism) : RandMech where
  D   := M.D
  X   := fun P m v => M.X (toBidList P) m v
  Pay := fun P m v => M.Pay (toBidList P) m v
  Y   := fun P a b => M.Y (toBidList P) a b

theorem fullToRand_axioms (M : FullMechanism)
    (hfeas : IsFeas M) (hnpt : IsNPT M) (hir : IsIR M) (hdsic : IsDSIC M) (hfnp : IsFNP M) :
    Axioms (fullToRand M) where
  hD := M.hD
  supp := by
    intro P m v h0
    by_cases hg : 1 ≤ m ∧ m ≤ 3 ∧ 1 ≤ v ∧ v ≤ 3
    · exact hfeas.1 (toBidList P) m v (by rw [countBids_toBidList P m v ⟨hg.1, hg.2.1⟩ ⟨hg.2.2.1, hg.2.2.2⟩]; exact h0)
    · have hzero : countBids (toBidList P) m v = 0 := by
        unfold countBids toBidList
        simp only [List.filter_append, List.length_append, filter_replicate_eq, chOf]
        have hbad : ∀ c w, (1 ≤ c ∧ c ≤ 3 ∧ 1 ≤ w ∧ w ≤ 3) → ¬(c = m ∧ w = v) := by
          intro c w hcw ⟨rfl, rfl⟩; exact hg hcw
        simp [hbad 1 1 (by omega), hbad 1 2 (by omega), hbad 1 3 (by omega),
              hbad 2 1 (by omega), hbad 2 2 (by omega), hbad 2 3 (by omega),
              hbad 3 1 (by omega), hbad 3 2 (by omega), hbad 3 3 (by omega)]
      exact hfeas.1 (toBidList P) m v hzero
  ysupp := by
    intro P a b h0
    have hz1 : ∀ x, P 1 x = 0 → countBids (toBidList P) 1 x = 0 := by
      intro x hx
      by_cases hx3 : 1 ≤ x ∧ x ≤ 3
      · rw [countBids_toBidList P 1 x ⟨by omega, by omega⟩ hx3]; exact hx
      · unfold countBids toBidList
        simp only [List.filter_append, List.length_append, filter_replicate_eq, chOf]
        have hne : ∀ w, 1 ≤ w → w ≤ 3 → w ≠ x := fun w h1 h3 h => hx3 ⟨by omega, by omega⟩
        simp [hne 1 (by omega) (by omega), hne 2 (by omega) (by omega), hne 3 (by omega) (by omega)]
    have hz2 : ∀ y, P 2 y = 0 → countBids (toBidList P) 2 y = 0 := by
      intro y hy
      by_cases hy3 : 1 ≤ y ∧ y ≤ 3
      · rw [countBids_toBidList P 2 y ⟨by omega, by omega⟩ hy3]; exact hy
      · unfold countBids toBidList
        simp only [List.filter_append, List.length_append, filter_replicate_eq, chOf]
        have hne : ∀ w, 1 ≤ w → w ≤ 3 → w ≠ y := fun w h1 h3 h => hy3 ⟨by omega, by omega⟩
        simp [hne 1 (by omega) (by omega), hne 2 (by omega) (by omega), hne 3 (by omega) (by omega)]
    exact hfeas.2.1 (toBidList P) a b (h0.imp (hz1 a) (hz2 b))
  xnn := fun P m v => hfeas.2.2.1 (toBidList P) m v
  ynn := fun P a b => hfeas.2.2.2.1 (toBidList P) a b
  feas := fun P => hfeas.2.2.2.2.1 (toBidList P)
  yA := fun P a => hfeas.2.2.2.2.2.1 (toBidList P) a
  yB := fun P b => hfeas.2.2.2.2.2.2 (toBidList P) b
  npt := fun P m v => hnpt (toBidList P) m v
  ir := fun P m v => hir (toBidList P) m v
  dsic := by
    intro P P' m v m' v' hgm hgm' hp hdev
    have hdev_c : IsDev1 (countBids (toBidList P)) m v m' v' (countBids (toBidList P')) := by
      intro x y
      by_cases hxy : 1 ≤ x ∧ x ≤ 3 ∧ 1 ≤ y ∧ y ≤ 3
      · rw [countBids_toBidList P x y ⟨hxy.1, hxy.2.1⟩ ⟨hxy.2.2.1, hxy.2.2.2⟩,
            countBids_toBidList P' x y ⟨hxy.1, hxy.2.1⟩ ⟨hxy.2.2.1, hxy.2.2.2⟩]
        exact hdev x y
      · have hc0 : ∀ Q : Prof, countBids (toBidList Q) x y = 0 := fun Q => by
          unfold countBids toBidList
          simp only [List.filter_append, List.length_append, filter_replicate_eq, chOf]
          have hbad : ∀ c w, (1 ≤ c ∧ c ≤ 3 ∧ 1 ≤ w ∧ w ≤ 3) → ¬(c = x ∧ w = y) := by
            intro c w hcw ⟨rfl, rfl⟩; exact hxy hcw
          simp [hbad 1 1 (by omega), hbad 1 2 (by omega), hbad 1 3 (by omega),
                hbad 2 1 (by omega), hbad 2 2 (by omega), hbad 2 3 (by omega),
                hbad 3 1 (by omega), hbad 3 2 (by omega), hbad 3 3 (by omega)]
        have hi1 : ind m v x y = 0 := by unfold ind; unfold grid at hgm; split <;> omega
        have hi2 : ind m' v' x y = 0 := by unfold ind; unfold grid at hgm'; split <;> omega
        rw [hc0 P, hc0 P', hi1, hi2]
    have hres := hdsic (toBidList P) (toBidList P') m v m' v' hgm hgm'
      (by rw [countBids_toBidList P m v ⟨hgm.1, hgm.2.1⟩ ⟨hgm.2.2.1, hgm.2.2.2⟩]; exact hp) hdev_c
    rw [countBids_toBidList P m v ⟨hgm.1, hgm.2.1⟩ ⟨hgm.2.2.1, hgm.2.2.2⟩,
        countBids_toBidList P' m' v' ⟨hgm'.1, hgm'.2.1⟩ ⟨hgm'.2.2.1, hgm'.2.2.2⟩] at hres
    exact hres
  fnpSame := by
    intro P P'' m v m1 v1 hgm hg1 hp hdev
    have hdev_c : IsDev2 (countBids (toBidList P)) m v m1 v1 m1 v1 (countBids (toBidList P'')) := by
      intro x y
      by_cases hxy : 1 ≤ x ∧ x ≤ 3 ∧ 1 ≤ y ∧ y ≤ 3
      · rw [countBids_toBidList P x y ⟨hxy.1, hxy.2.1⟩ ⟨hxy.2.2.1, hxy.2.2.2⟩,
            countBids_toBidList P'' x y ⟨hxy.1, hxy.2.1⟩ ⟨hxy.2.2.1, hxy.2.2.2⟩]
        exact hdev x y
      · have hc0 : ∀ Q : Prof, countBids (toBidList Q) x y = 0 := fun Q => by
          unfold countBids toBidList
          simp only [List.filter_append, List.length_append, filter_replicate_eq, chOf]
          have hbad : ∀ c w, (1 ≤ c ∧ c ≤ 3 ∧ 1 ≤ w ∧ w ≤ 3) → ¬(c = x ∧ w = y) := by
            intro c w hcw ⟨rfl, rfl⟩; exact hxy hcw
          simp [hbad 1 1 (by omega), hbad 1 2 (by omega), hbad 1 3 (by omega),
                hbad 2 1 (by omega), hbad 2 2 (by omega), hbad 2 3 (by omega),
                hbad 3 1 (by omega), hbad 3 2 (by omega), hbad 3 3 (by omega)]
        have hi1 : ind m v x y = 0 := by unfold ind; unfold grid at hgm; split <;> omega
        have hi2 : ind m1 v1 x y = 0 := by unfold ind; unfold grid at hg1; split <;> omega
        rw [hc0 P, hc0 P'', hi1, hi2]
    have hres := hfnp.1 (toBidList P) (toBidList P'') m v m1 v1 hgm hg1
      (by rw [countBids_toBidList P m v ⟨hgm.1, hgm.2.1⟩ ⟨hgm.2.2.1, hgm.2.2.2⟩]; exact hp) hdev_c
    rw [countBids_toBidList P m v ⟨hgm.1, hgm.2.1⟩ ⟨hgm.2.2.1, hgm.2.2.2⟩,
        countBids_toBidList P'' m1 v1 ⟨hg1.1, hg1.2.1⟩ ⟨hg1.2.2.1, hg1.2.2.2⟩] at hres
    exact hres
  fnpDiff := by
    intro P P'' m v m1 v1 m2 v2 hgm hg1 hg2 hp hne hdev
    have hdev_c : IsDev2 (countBids (toBidList P)) m v m1 v1 m2 v2 (countBids (toBidList P'')) := by
      intro x y
      by_cases hxy : 1 ≤ x ∧ x ≤ 3 ∧ 1 ≤ y ∧ y ≤ 3
      · rw [countBids_toBidList P x y ⟨hxy.1, hxy.2.1⟩ ⟨hxy.2.2.1, hxy.2.2.2⟩,
            countBids_toBidList P'' x y ⟨hxy.1, hxy.2.1⟩ ⟨hxy.2.2.1, hxy.2.2.2⟩]
        exact hdev x y
      · have hc0 : ∀ Q : Prof, countBids (toBidList Q) x y = 0 := fun Q => by
          unfold countBids toBidList
          simp only [List.filter_append, List.length_append, filter_replicate_eq, chOf]
          have hbad : ∀ c w, (1 ≤ c ∧ c ≤ 3 ∧ 1 ≤ w ∧ w ≤ 3) → ¬(c = x ∧ w = y) := by
            intro c w hcw ⟨rfl, rfl⟩; exact hxy hcw
          simp [hbad 1 1 (by omega), hbad 1 2 (by omega), hbad 1 3 (by omega),
                hbad 2 1 (by omega), hbad 2 2 (by omega), hbad 2 3 (by omega),
                hbad 3 1 (by omega), hbad 3 2 (by omega), hbad 3 3 (by omega)]
        have hi1 : ind m v x y = 0 := by unfold ind; unfold grid at hgm; split <;> omega
        have hi2 : ind m1 v1 x y = 0 := by unfold ind; unfold grid at hg1; split <;> omega
        have hi3 : ind m2 v2 x y = 0 := by unfold ind; unfold grid at hg2; split <;> omega
        rw [hc0 P, hc0 P'', hi1, hi2, hi3]
    have hres := hfnp.2 (toBidList P) (toBidList P'') m v m1 v1 m2 v2 hgm hg1 hg2
      (by rw [countBids_toBidList P m v ⟨hgm.1, hgm.2.1⟩ ⟨hgm.2.2.1, hgm.2.2.2⟩]; exact hp) hne hdev_c
    rw [countBids_toBidList P m v ⟨hgm.1, hgm.2.1⟩ ⟨hgm.2.2.1, hgm.2.2.2⟩,
        countBids_toBidList P'' m1 v1 ⟨hg1.1, hg1.2.1⟩ ⟨hg1.2.2.1, hg1.2.2.2⟩,
        countBids_toBidList P'' m2 v2 ⟨hg2.1, hg2.2.1⟩ ⟨hg2.2.2.1, hg2.2.2.2⟩] at hres
    exact hres

theorem opt_full_toBidList (P : Prof) : opt_full (toBidList P) = opt P := by
  unfold opt_full opt topV
  rw [countBids_toBidList P 1 3 (by omega) (by omega),
      countBids_toBidList P 1 2 (by omega) (by omega),
      countBids_toBidList P 1 1 (by omega) (by omega),
      countBids_toBidList P 2 3 (by omega) (by omega),
      countBids_toBidList P 2 2 (by omega) (by omega),
      countBids_toBidList P 2 1 (by omega) (by omega),
      countBids_toBidList P 3 3 (by omega) (by omega),
      countBids_toBidList P 3 2 (by omega) (by omega),
      countBids_toBidList P 3 1 (by omega) (by omega)]

/--
  THEOREM 2 — `farkas_ub_universal`:
  For EVERY `M : FullMechanism` obeying universal `IsSym`, `IsFeas`, `IsNPT`, `IsIR`, `IsDSIC`, `IsFNP`:
    (a) For EVERY `N >= 3`, there exists a valid bid list `bs` with `2 <= bs.length <= N` such that
        `U_den N * W_full M bs <= U_num N * opt_full bs * M.D` (with `U(3) = 34/35`, `U(4) = 58/61`);
    (b) Asymptotically (`inf_N U(N) = 12/13`): for EVERY `eps = epsNum / epsDen > 0`, there exists
        `N >= 3` and a valid bid list `bs` of length `2 <= bs.length <= N` with
        `(13 * epsDen) * W_full M bs <= (12 * epsDen + 13 * epsNum) * opt_full bs * M.D`.
-/
theorem farkas_ub_universal (M : FullMechanism)
    (_hsym : IsSym M) (hfeas : IsFeas M) (hnpt : IsNPT M) (hir : IsIR M) (hdsic : IsDSIC M) (hfnp : IsFNP M) :
    (∀ N : Nat, N ≥ 3 →
      ∃ bs : BidList, validBidList bs ∧ bs.length ≤ N ∧
        U_den N * W_full M bs ≤ U_num N * opt_full bs * M.D) ∧
    (U_num 3 = 34 ∧ U_den 3 = 35 ∧ U_num 4 = 58 ∧ U_den 4 = 61) ∧
    (∀ epsNum epsDen : Int, epsNum > 0 → epsDen > 0 →
      ∃ N : Nat, N ≥ 3 ∧
        ∃ bs : BidList, validBidList bs ∧ bs.length ≤ N ∧
          (13 * epsDen) * W_full M bs ≤ (12 * epsDen + 13 * epsNum) * opt_full bs * M.D) := by
  have hax := fullToRand_axioms M hfeas hnpt hir hdsic hfnp
  refine ⟨?_, ⟨by decide, by decide, by decide, by decide⟩, ?_⟩
  · intro N hN
    rcases ub_half (fullToRand M) hax N hN with ⟨P, hsz2, hszN, heff⟩
    refine ⟨toBidList P, validBidList_toBidList P hsz2, by rw [length_toBidList]; exact hszN, ?_⟩
    rw [opt_full_toBidList]
    exact heff
  · intro epsNum epsDen heps hden
    rcases ub_limit epsNum epsDen heps hden with ⟨N, hN, hforall⟩
    rcases hforall (fullToRand M) hax with ⟨P, hsz2, hszN, heff⟩
    refine ⟨N, hN, toBidList P, validBidList_toBidList P hsz2, by rw [length_toBidList]; exact hszN, ?_⟩
    rw [opt_full_toBidList]
    exact heff

/--
  MASTER THEOREM — `universal_m2_V3_fnp_pinch`:
  ONE shared `FullMechanism` type over arbitrary finite single-minded bid lists (`m = 2`, `V = {1,2,3}`,
  `n >= 2`, randomized allocations in `[0, 1]`, explicit NPT monetary payments `0 <= p_i <= v_i * x_i`)
  sealing BOTH the universal `12/13` lower bound WITH arbitrary-arity `1 -> k` `IsFNP_allK`
  (`d26FullMech_isFNP_allK`, `d26_mech_universal_sound`) AND the universal for-all-N Farkas
  upper bound `U(N) -> 12/13` (`farkas_ub_universal`, `U(3) = 34/35`, `U(4) = 58/61`).
-/

-- ============================================================================
-- 6. ARBITRARY-ARITY `1 -> k` (`∀ k >= 1`) FALSE-NAME-PROOFNESS
--    (`IsFNP_allK`) VIA FULL 3-CHANNEL MULTILINEAR HYPERCUBE CONVEXITY
-- ============================================================================

def bundleOf : Nat → Bundle
  | 1 => Bundle.A
  | 2 => Bundle.B
  | _ => Bundle.AB

theorem chOf_bundleOf (m : Nat) (h1 : 1 ≤ m) (h3 : m ≤ 3) : chOf (bundleOf m) = m := by
  have hm : m = 1 ∨ m = 2 ∨ m = 3 := by omega
  rcases hm with rfl | rfl | rfl <;> rfl

def validFakes (f : BidList) : Prop :=
  f ≠ [] ∧ ∀ b ∈ f, 1 ≤ b.2 ∧ b.2 ≤ 3

def dPos (P' : Prof) (c w : Nat) : Int :=
  if P' c w = 0 then 1 else (P' c w : Int)

def chDenom (P' : Prof) (c : Nat) : Int :=
  dPos P' c 1 * dPos P' c 2 * dPos P' c 3

def chCof (P' : Prof) (c w : Nat) : Int :=
  match w with
  | 1 => dPos P' c 2 * dPos P' c 3
  | 2 => dPos P' c 1 * dPos P' c 3
  | _ => dPos P' c 1 * dPos P' c 2

def allDenom (P' : Prof) : Int :=
  chDenom P' 1 * chDenom P' 2 * chDenom P' 3

theorem dPos_pos (P' : Prof) (c w : Nat) : 1 ≤ dPos P' c w := by
  unfold dPos; split <;> omega

theorem chCof_pos (P' : Prof) (c w : Nat) : 1 ≤ chCof P' c w := by
  have h1 := dPos_pos P' c 1
  have h2 := dPos_pos P' c 2
  have h3 := dPos_pos P' c 3
  unfold chCof
  match w with
  | 1 => exact Int.mul_le_mul h2 h3 (by omega) (by omega)
  | 2 => exact Int.mul_le_mul h1 h3 (by omega) (by omega)
  | 0 => exact Int.mul_le_mul h1 h2 (by omega) (by omega)
  | _ + 3 => exact Int.mul_le_mul h1 h2 (by omega) (by omega)

theorem chDenom_pos (P' : Prof) (c : Nat) : 1 ≤ chDenom P' c := by
  have h1 := dPos_pos P' c 1
  have h2 := dPos_pos P' c 2
  have h3 := dPos_pos P' c 3
  unfold chDenom
  have h12 : 1 ≤ dPos P' c 1 * dPos P' c 2 := Int.mul_le_mul h1 h2 (by omega) (by omega)
  exact Int.mul_le_mul h12 h3 (by omega) (by omega)

theorem dPos_mul_chCof (P' : Prof) (c w : Nat) (h1 : 1 ≤ w) (h3 : w ≤ 3) :
    dPos P' c w * chCof P' c w = chDenom P' c := by
  have hw : w = 1 ∨ w = 2 ∨ w = 3 := by omega
  rcases hw with rfl | rfl | rfl <;> (simp only [chCof, chDenom]; ac_rfl)

theorem countBids_append (bs1 bs2 : BidList) (m v : Nat) :
    countBids (bs1 ++ bs2) m v = countBids bs1 m v + countBids bs2 m v := by
  unfold countBids; simp [List.filter_append, List.length_append]

theorem countBids_cons (b : Bundle × Nat) (bs : BidList) (m v : Nat) :
    countBids (b :: bs) m v = countBids bs m v + (if chOf b.1 = m ∧ b.2 = v then 1 else 0) := by
  unfold countBids; simp only [List.filter_cons]
  by_cases h : chOf b.1 = m ∧ b.2 = v <;> simp [h]

/-- Exact expected coalition utility (cleared by `allDenom (countBids (r ++ f)) > 0`) for a
    single-minded bidder of true type `(m, v)` submitting an arbitrary non-empty fake list `f`
    against rival profile `r` in mechanism `M : FullMechanism`.
    Evaluates the UNION of won goods (`A` or `AB` for `m=1`, `B` or `AB` for `m=2`,
    joint `A+B` or direct `AB` for `m=3`) minus total expected payment across all fake identities. -/
def coalitionUtilScaled (M : FullMechanism) (r f : BidList) (m v : Nat) : Int :=
  let bs' := r ++ f
  let P' := countBids bs'
  let F := countBids f
  let D1 := chDenom P' 1
  let D2 := chDenom P' 2
  let D3 := chDenom P' 3
  let winA := D2 * D3 * sumV (fun a => (F 1 a : Int) * chCof P' 1 a * M.X bs' 1 a)
  let winB := D1 * D3 * sumV (fun b => (F 2 b : Int) * chCof P' 2 b * M.X bs' 2 b)
  let winG := D1 * D2 * sumV (fun g => (F 3 g : Int) * chCof P' 3 g * M.X bs' 3 g)
  let winAB := D3 * sumV (fun a => sumV (fun b =>
    (F 1 a : Int) * chCof P' 1 a * (F 2 b : Int) * chCof P' 2 b * M.Y bs' a b))
  let payA := D2 * D3 * sumV (fun a => (F 1 a : Int) * chCof P' 1 a * M.Pay bs' 1 a)
  let payB := D1 * D3 * sumV (fun b => (F 2 b : Int) * chCof P' 2 b * M.Pay bs' 2 b)
  let payG := D1 * D2 * sumV (fun g => (F 3 g : Int) * chCof P' 3 g * M.Pay bs' 3 g)
  let cov : Int :=
    match m with
    | 1 => (v : Int) * (winA + winG)
    | 2 => (v : Int) * (winB + winG)
    | _ => (v : Int) * (winAB + winG)
  cov - (payA + payB + payG)

/-- Universal arbitrary-arity `1 -> k` False-Name-Proofness (`∀ k >= 1`) on `FullMechanism`:
    For EVERY rival bid list `r`, EVERY true type `(m, v)` in `{A, B, AB} × {1, 2, 3}`,
    and EVERY non-empty valid fake list `f` of ANY arity `k = f.length >= 1`,
    coalition expected utility on `r ++ f` cannot exceed truthful utility on `(bundleOf m, v) :: r`. -/
def IsFNP_allK (M : FullMechanism) : Prop :=
  ∀ (r f : BidList) (m v : Nat),
    grid m v →
    (∀ b ∈ r, 1 ≤ b.2 ∧ b.2 ≤ 3) →
    validFakes f →
    let bs := (bundleOf m, v) :: r
    (countBids bs m v : Int) * coalitionUtilScaled M r f m v ≤
      allDenom (countBids (r ++ f)) * U_full M bs m v

-- ---- 6A. Channel structural & corner-pair lemmas for `d26FullMech_isFNP_allK` ----

theorem topV_mono_add (R F : Prof) (c : Nat) :
    topV R c ≤ topV (fun x y => R x y + F x y) c := by
  unfold topV
  by_cases r3 : R c 3 > 0
  · simp [r3, show R c 3 + F c 3 > 0 by omega]
  · by_cases r2 : R c 2 > 0
    · by_cases p3 : R c 3 + F c 3 > 0 <;> simp [r3, r2, p3, show R c 2 + F c 2 > 0 by omega]
    · by_cases r1 : R c 1 > 0
      · by_cases p3 : R c 3 + F c 3 > 0 <;> by_cases p2 : R c 2 + F c 2 > 0 <;>
          simp [r3, r2, r1, p3, p2, show R c 1 + F c 1 > 0 by omega]
      · simp [r3, r2, r1]

theorem topV_eq_when_rival_at_top (R F : Prof) (c : Nat)
    (hp : topV (fun x y => R x y + F x y) c > 0)
    (hr : R c (topV (fun x y => R x y + F x y) c) > 0) :
    topV R c = topV (fun x y => R x y + F x y) c := by
  have hle := topV_mono_add R F c
  have hge := topV_ge_of_pos R c (topV (fun x y => R x y + F x y) c) (by omega) (topV_le3 _ c) hr
  omega

theorem topV_strict_when_no_rival_at_top (R F : Prof) (c : Nat)
    (hp : topV (fun x y => R x y + F x y) c > 0)
    (hr0 : R c (topV (fun x y => R x y + F x y) c) = 0) :
    topV R c < topV (fun x y => R x y + F x y) c := by
  have hle := topV_mono_add R F c
  by_cases heq : topV R c = topV (fun x y => R x y + F x y) c
  · have hpos := topV_pos_mem R c (by omega)
    rw [heq] at hpos; omega
  · omega

theorem secondV_bounds_of_unique_strict (R F : Prof) (c : Nat)
    (hp : topV (fun x y => R x y + F x y) c > 0)
    (huniq : R c (topV (fun x y => R x y + F x y) c) + F c (topV (fun x y => R x y + F x y) c) = 1)
    (hlt : topV R c < topV (fun x y => R x y + F x y) c) :
    topV R c ≤ secondV (fun x y => R x y + F x y) c ∧
    secondV (fun x y => R x y + F x y) c < topV (fun x y => R x y + F x y) c := by
  have ht := topV_le3 (fun x y => R x y + F x y) c
  have htc : topV (fun x y => R x y + F x y) c = 1 ∨
             topV (fun x y => R x y + F x y) c = 2 ∨
             topV (fun x y => R x y + F x y) c = 3 := by omega
  rcases htc with h1 | h2 | h3
  · rw [h1] at huniq hlt ⊢
    have hr0 : topV R c = 0 := by omega
    rw [hr0]
    unfold topV at h1; unfold secondV
    by_cases p3 : R c 3 + F c 3 > 0
    · simp [p3] at h1
    · by_cases p2 : R c 2 + F c 2 > 0
      · simp [p3, p2] at h1
      · simp [show ¬(R c 3 + F c 3 ≥ 2) by omega, show ¬(R c 3 + F c 3 = 1) by omega,
              show ¬(R c 2 + F c 2 ≥ 2) by omega, show ¬(R c 2 + F c 2 = 1) by omega,
              show ¬(R c 1 + F c 1 ≥ 2) by omega]
  · rw [h2] at huniq hlt ⊢
    unfold topV at h2; unfold secondV
    by_cases p3 : R c 3 + F c 3 > 0
    · simp [p3] at h2
    · have hrc : topV R c = 0 ∨ topV R c = 1 := by omega
      rcases hrc with hr0 | hr1
      · rw [hr0]
        simp [show ¬(R c 3 + F c 3 ≥ 2) by omega, show ¬(R c 3 + F c 3 = 1) by omega, huniq]
        split <;> omega
      · have hr1pos : R c 1 > 0 := by have := topV_pos_mem R c (by omega); rw [hr1] at this; exact this
        rw [hr1]
        simp [show ¬(R c 3 + F c 3 ≥ 2) by omega, show ¬(R c 3 + F c 3 = 1) by omega,
              huniq, show R c 1 + F c 1 > 0 by omega]
  · rw [h3] at huniq hlt ⊢
    unfold secondV
    have hrc : topV R c = 0 ∨ topV R c = 1 ∨ topV R c = 2 := by omega
    rcases hrc with hr0 | hr1 | hr2
    · rw [hr0]
      simp [huniq]
      split <;> (try split) <;> omega
    · have hr1pos : R c 1 > 0 := by have := topV_pos_mem R c (by omega); rw [hr1] at this; exact this
      rw [hr1]
      simp [huniq, show R c 1 + F c 1 > 0 by omega]
      split <;> omega
    · have hr2pos : R c 2 > 0 := by have := topV_pos_mem R c (by omega); rw [hr2] at this; exact this
      rw [hr2]
      simp [huniq, show R c 2 + F c 2 > 0 by omega]

/-- Pay evaluation helper for a single channel option `(n, al, pm, sub)` at state `(a, b, g)`. -/
def optPayCh (c : Nat) (o : Nat × Int × Nat × Nat) (a b g : Nat) : Int :=
  match c with
  | 1 => match o.2.2.1 with
         | 0 => 0
         | 1 => pa_i o.1 o.2.2.2 b g
         | _ => (o.1 : Int) * (qa_i a b g + qab_i a b g)
  | 2 => match o.2.2.1 with
         | 0 => 0
         | 1 => pb_i o.1 a o.2.2.2 g
         | _ => (o.1 : Int) * (qb_i a b g + qab_i a b g)
  | _ => match o.2.2.1 with
         | 0 => 0
         | 1 => pg_i o.1 a b o.2.2.2
         | _ => (o.1 : Int) * qg_i a b g

/-- Aggregate payment of `mech12_13` in channel `c` at its top bid (0 if channel empty). -/
def mechTopPayCh (P' : Prof) (c : Nat) : Int :=
  let t := topV P' c
  if t > 0 then mech12_13.Pay P' c t else 0

/-- Key single-channel corner-pair theorem: for ANY channel `c ∈ {1,2,3}` and ANY rival `R` + fake `F`,
    there exist `o0, o1 ∈ cornerOpts (topV R c)` BOTH with `top = topV (R+F) c` whose weighted
    combination `(d - m) * · + m * ·` reproduces EXACTLY the fake winning share `m` and payment `m * Pay`! -/
theorem channel_corner_pair (R F : Prof) (c : Nat) (hc1 : 1 ≤ c) (hc3 : c ≤ 3) :
    let P' : Prof := fun x y => R x y + F x y
    let pTop := topV P' c
    let mC : Int := if pTop = 0 then 0 else (F c pTop : Int)
    let dC : Int := if pTop = 0 then 1 else (P' c pTop : Int)
    ∃ o0 o1 : Nat × Int × Nat × Nat,
      o0 ∈ cornerOpts (topV R c) ∧
      o1 ∈ cornerOpts (topV R c) ∧
      o0.1 = pTop ∧ o1.1 = pTop ∧
      0 ≤ mC ∧ mC ≤ dC ∧ 1 ≤ dC ∧
      (dC - mC) * o0.2.1 + mC * o1.2.1 = mC ∧
      (dC - mC) * optPayCh c o0 (topV P' 1) (topV P' 2) (topV P' 3) +
        mC * optPayCh c o1 (topV P' 1) (topV P' 2) (topV P' 3) =
        mC * mechTopPayCh P' c := by
  intro P' pTop mC dC
  have hrLe := topV_le3 R c
  have hpLe := topV_le3 P' c
  have hmono := topV_mono_add R F c
  have hpay_eq_1 : pTop > 0 → P' c pTop = 1 →
      optPayCh c (pTop, 1, 1, secondV P' c) (topV P' 1) (topV P' 2) (topV P' 3) = mechTopPayCh P' c := by
    intro hpos h1
    dsimp only [pTop] at hpos h1
    have hcc : c = 1 ∨ c = 2 ∨ c = 3 := by omega
    rcases hcc with rfl | rfl | rfl
    · unfold optPayCh mechTopPayCh mech12_13; dsimp only [pTop]; simp [hpos, h1]
    · unfold optPayCh mechTopPayCh mech12_13; dsimp only [pTop]; simp [hpos, h1]
    · unfold optPayCh mechTopPayCh mech12_13; dsimp only [pTop]; simp [hpos, h1]
  have hpay_eq_2 : pTop > 0 → P' c pTop ≠ 1 →
      optPayCh c (pTop, 1, 2, pTop) (topV P' 1) (topV P' 2) (topV P' 3) = mechTopPayCh P' c := by
    intro hpos hne
    dsimp only [pTop] at hpos hne
    have hcc : c = 1 ∨ c = 2 ∨ c = 3 := by omega
    rcases hcc with rfl | rfl | rfl
    · unfold optPayCh mechTopPayCh mech12_13; dsimp only [pTop]; simp [hpos, hne]
    · unfold optPayCh mechTopPayCh mech12_13; dsimp only [pTop]; simp [hpos, hne]
    · unfold optPayCh mechTopPayCh mech12_13; dsimp only [pTop]; simp [hpos, hne]
  have hpay0 : ∀ r, optPayCh c (r, 0, 0, 0) (topV P' 1) (topV P' 2) (topV P' 3) = 0 := by
    intro r; have hcc : c = 1 ∨ c = 2 ∨ c = 3 := by omega
    rcases hcc with rfl | rfl | rfl <;> rfl
  by_cases hp0 : pTop = 0
  · have hr0 : topV R c = 0 := by dsimp only [pTop, P'] at hp0; omega
    refine ⟨(0, 0, 0, 0), (0, 0, 0, 0), ?_, ?_, hp0.symm, hp0.symm, ?_, ?_, ?_, ?_, ?_⟩
    · rw [hr0]; exact mem_cornerOpts_zero 0 (by omega)
    · rw [hr0]; exact mem_cornerOpts_zero 0 (by omega)
    · simp [mC, hp0]
    · simp [mC, dC, hp0]
    · simp [dC, hp0]
    · simp [mC, dC, hp0]
    · rw [hpay0]; simp [mC, dC, hp0]
  · have hppos : pTop > 0 := by omega
    have hPpos : P' c pTop > 0 := topV_pos_mem P' c hppos
    have hmC_eq : mC = (F c pTop : Int) := by simp [mC, hp0]
    have hdC_eq : dC = (P' c pTop : Int) := by simp [dC, hp0]
    have hm_le_d : mC ≤ dC := by rw [hmC_eq, hdC_eq]; dsimp only [P']; omega
    have hd_ge1 : 1 ≤ dC := by rw [hdC_eq]; omega
    have hm_nn : 0 ≤ mC := by rw [hmC_eq]; omega
    by_cases hF0 : F c pTop = 0
    · have hRpos : R c pTop > 0 := by dsimp only [P'] at hPpos; omega
      have hReq : topV R c = pTop := topV_eq_when_rival_at_top R F c hppos hRpos
      refine ⟨(pTop, 0, 0, 0), (pTop, 0, 0, 0), ?_, ?_, rfl, rfl, hm_nn, hm_le_d, hd_ge1, ?_, ?_⟩
      · rw [hReq]; exact mem_cornerOpts_zero pTop hpLe
      · rw [hReq]; exact mem_cornerOpts_zero pTop hpLe
      · rw [hmC_eq, hF0]; simp
      · rw [hpay0, hmC_eq, hF0]; simp
    · by_cases hR0 : R c pTop = 0
      · have hmd : mC = dC := by rw [hmC_eq, hdC_eq]; dsimp only [P']; omega
        have hlt : topV R c < pTop := topV_strict_when_no_rival_at_top R F c hppos hR0
        by_cases h1 : P' c pTop = 1
        · have hsb := secondV_bounds_of_unique_strict R F c hppos h1 hlt
          have hmem := mem_cornerOpts_strict_uniq (topV R c) pTop (secondV P' c) hrLe hpLe hlt hsb.1 hsb.2
          refine ⟨(pTop, 1, 1, secondV P' c), (pTop, 1, 1, secondV P' c), hmem, hmem, rfl, rfl, hm_nn, hm_le_d, hd_ge1, ?_, ?_⟩
          · rw [hmd]; simp
          · rw [hmd, hpay_eq_1 hppos h1]; simp
        · have hmem := mem_cornerOpts_strict_tie (topV R c) pTop hrLe hpLe hlt
          refine ⟨(pTop, 1, 2, pTop), (pTop, 1, 2, pTop), hmem, hmem, rfl, rfl, hm_nn, hm_le_d, hd_ge1, ?_, ?_⟩
          · rw [hmd]; simp
          · rw [hmd, hpay_eq_2 hppos h1]; simp
      · have hRpos : R c pTop > 0 := by omega
        have hReq : topV R c = pTop := topV_eq_when_rival_at_top R F c hppos hRpos
        have hne1 : P' c pTop ≠ 1 := by dsimp only [P']; omega
        have hmem0 : (pTop, (0 : Int), 0, 0) ∈ cornerOpts (topV R c) := by rw [hReq]; exact mem_cornerOpts_zero pTop hpLe
        have hmem1 : (pTop, (1 : Int), 2, pTop) ∈ cornerOpts (topV R c) := by rw [hReq]; exact mem_cornerOpts_tie pTop hpLe hppos
        refine ⟨(pTop, 0, 0, 0), (pTop, 1, 2, pTop), hmem0, hmem1, rfl, rfl, hm_nn, hm_le_d, hd_ge1, ?_, ?_⟩
        · simp
        · rw [hpay0, hpay_eq_2 hppos hne1]; simp

/-- Exact 3-level weighted average of `evalCorner` over 8 corners with common `(a, b, g)`. -/
theorem weighted8_evalCorner
    (mt vt a b g : Nat) (hmt : 1 ≤ mt ∧ mt ≤ 3)
    (oA0 oA1 oB0 oB1 oG0 oG1 : Nat × Int × Nat × Nat)
    (mA dA mB dB mG dG payA payB payG : Int)
    (ha0 : oA0.1 = a) (ha1 : oA1.1 = a) (hb0 : oB0.1 = b) (hb1 : oB1.1 = b) (hg0 : oG0.1 = g) (hg1 : oG1.1 = g)
    (halA : (dA - mA) * oA0.2.1 + mA * oA1.2.1 = mA)
    (halB : (dB - mB) * oB0.2.1 + mB * oB1.2.1 = mB)
    (halG : (dG - mG) * oG0.2.1 + mG * oG1.2.1 = mG)
    (hpA : (dA - mA) * optPayCh 1 oA0 a b g + mA * optPayCh 1 oA1 a b g = mA * payA)
    (hpB : (dB - mB) * optPayCh 2 oB0 a b g + mB * optPayCh 2 oB1 a b g = mB * payB)
    (hpG : (dG - mG) * optPayCh 3 oG0 a b g + mG * optPayCh 3 oG1 a b g = mG * payG) :
    (dA - mA) * ((dB - mB) * ((dG - mG) * evalCorner mt vt oA0 oB0 oG0 + mG * evalCorner mt vt oA0 oB0 oG1) +
      mB * ((dG - mG) * evalCorner mt vt oA0 oB1 oG0 + mG * evalCorner mt vt oA0 oB1 oG1)) +
    mA * ((dB - mB) * ((dG - mG) * evalCorner mt vt oA1 oB0 oG0 + mG * evalCorner mt vt oA1 oB0 oG1) +
      mB * ((dG - mG) * evalCorner mt vt oA1 oB1 oG0 + mG * evalCorner mt vt oA1 oB1 oG1)) =
    let qa := qa_i a b g; let qb := qb_i a b g; let qab := qab_i a b g; let qg := qg_i a b g
    let cov : Int :=
      if mt = 1 then (vt : Int) * (mA * dB * dG * (qa + qab) + dA * dB * mG * qg)
      else if mt = 2 then (vt : Int) * (dA * mB * dG * (qb + qab) + dA * dB * mG * qg)
      else (vt : Int) * (mA * mB * dG * qab + dA * dB * mG * qg)
    cov - (mA * dB * dG * payA + dA * mB * dG * payB + dA * dB * mG * payG) := by
  have stepG : ∀ (C K R x0 x1 y0 y1 : Int),
      (dG - mG) * x0 + mG * x1 = mG →
      (dG - mG) * y0 + mG * y1 = mG * payG →
      (dG - mG) * (C + x0 * K - (R + y0)) + mG * (C + x1 * K - (R + y1)) =
        dG * C + mG * K - (dG * R + mG * payG) := by
    intro C K R x0 x1 y0 y1 hx hy
    have h1 : (dG - mG) * C + mG * C = dG * C := by rw [Int.sub_mul]; omega
    have h2 : (dG - mG) * R + mG * R = dG * R := by rw [Int.sub_mul]; omega
    have h3 : (dG - mG) * (x0 * K) + mG * (x1 * K) = mG * K := by
      rw [← Int.mul_assoc, ← Int.mul_assoc, ← Int.add_mul, hx]
    simp only [Int.mul_sub, Int.mul_add]
    omega
  have hmc : mt = 1 ∨ mt = 2 ∨ mt = 3 := by omega
  have hev : ∀ (oA oB oG : Nat × Int × Nat × Nat), oA.1 = a → oB.1 = b → oG.1 = g →
      evalCorner mt vt oA oB oG =
        (if mt = 1 then oA.2.1 * ((vt : Int) * (qa_i a b g + qab_i a b g))
         else if mt = 2 then oB.2.1 * ((vt : Int) * (qb_i a b g + qab_i a b g))
         else oA.2.1 * oB.2.1 * ((vt : Int) * qab_i a b g))
        + oG.2.1 * ((vt : Int) * qg_i a b g)
        - ((optPayCh 1 oA a b g + optPayCh 2 oB a b g) + optPayCh 3 oG a b g) := by
    intro oA oB oG hA hB hG
    rcases oA with ⟨na1, alA, pmA, subA⟩
    rcases oB with ⟨nb1, alB, pmB, subB⟩
    rcases oG with ⟨ng1, alG, pmG, subG⟩
    dsimp only at hA hB hG; subst hA; subst hB; subst hG
    unfold evalCorner optPayCh; dsimp only
    rcases hmc with rfl | rfl | rfl
    · simp only [↓reduceIte]; rw [Int.mul_add]; congr 1; congr 1 <;> ac_rfl
    · simp only [show (2 : Nat) ≠ 1 by decide, ↓reduceIte]; rw [Int.mul_add]; congr 1; congr 1 <;> ac_rfl
    · simp only [show (3 : Nat) ≠ 1 by decide, show (3 : Nat) ≠ 2 by decide, ↓reduceIte]; rw [Int.mul_add]; congr 1; congr 1 <;> ac_rfl
  rw [hev oA0 oB0 oG0 ha0 hb0 hg0, hev oA0 oB0 oG1 ha0 hb0 hg1,
      hev oA0 oB1 oG0 ha0 hb1 hg0, hev oA0 oB1 oG1 ha0 hb1 hg1,
      hev oA1 oB0 oG0 ha1 hb0 hg0, hev oA1 oB0 oG1 ha1 hb0 hg1,
      hev oA1 oB1 oG0 ha1 hb1 hg0, hev oA1 oB1 oG1 ha1 hb1 hg1]
  rw [stepG _ _ _ _ _ _ _ halG hpG, stepG _ _ _ _ _ _ _ halG hpG,
      stepG _ _ _ _ _ _ _ halG hpG, stepG _ _ _ _ _ _ _ halG hpG]
  have hB1 : ∀ (K : Int), (dB - mB) * K + mB * K = dB * K := fun K => by rw [Int.sub_mul]; omega
  have hA1 : ∀ (K : Int), (dA - mA) * K + mA * K = dA * K := fun K => by rw [Int.sub_mul]; omega
  have stepB_const : ∀ (CA pA : Int),
      (dB - mB) * (dG * CA + mG * ((vt : Int) * qg_i a b g) - (dG * (pA + optPayCh 2 oB0 a b g) + mG * payG)) +
      mB * (dG * CA + mG * ((vt : Int) * qg_i a b g) - (dG * (pA + optPayCh 2 oB1 a b g) + mG * payG)) =
      dB * dG * CA + dB * mG * ((vt : Int) * qg_i a b g) - (dB * dG * pA + mB * dG * payB + dB * mG * payG) := by
    intro CA pA
    have t1 := hB1 (dG * CA)
    have t2 := hB1 (mG * ((vt : Int) * qg_i a b g))
    have t3 := hB1 (dG * pA)
    have t4 := hB1 (mG * payG)
    have t5 : (dB - mB) * (dG * optPayCh 2 oB0 a b g) + mB * (dG * optPayCh 2 oB1 a b g) = mB * dG * payB := by
      have : (dB - mB) * (dG * optPayCh 2 oB0 a b g) + mB * (dG * optPayCh 2 oB1 a b g) =
          dG * ((dB - mB) * optPayCh 2 oB0 a b g + mB * optPayCh 2 oB1 a b g) := by
        rw [Int.mul_add]; congr 1 <;> ac_rfl
      rw [this, hpB]; ac_rfl
    simp only [Int.mul_sub, Int.mul_add] at t1 t2 t3 t4 ⊢
    have a1 : dB * (dG * CA) = dB * dG * CA := by ac_rfl
    have a2 : dB * (mG * ((vt : Int) * qg_i a b g)) = dB * mG * ((vt : Int) * qg_i a b g) := by ac_rfl
    have a3 : dB * (dG * pA) = dB * dG * pA := by ac_rfl
    have a4 : dB * (mG * payG) = dB * mG * payG := by ac_rfl
    omega
  have stepB_lin : ∀ (CB pA : Int),
      (dB - mB) * (dG * (oB0.2.1 * CB) + mG * ((vt : Int) * qg_i a b g) - (dG * (pA + optPayCh 2 oB0 a b g) + mG * payG)) +
      mB * (dG * (oB1.2.1 * CB) + mG * ((vt : Int) * qg_i a b g) - (dG * (pA + optPayCh 2 oB1 a b g) + mG * payG)) =
      mB * dG * CB + dB * mG * ((vt : Int) * qg_i a b g) - (dB * dG * pA + mB * dG * payB + dB * mG * payG) := by
    intro CB pA
    have t1 : (dB - mB) * (dG * (oB0.2.1 * CB)) + mB * (dG * (oB1.2.1 * CB)) = mB * dG * CB := by
      have : (dB - mB) * (dG * (oB0.2.1 * CB)) + mB * (dG * (oB1.2.1 * CB)) =
          ((dB - mB) * oB0.2.1 + mB * oB1.2.1) * (dG * CB) := by
        rw [Int.add_mul]; congr 1 <;> ac_rfl
      rw [this, halB]; ac_rfl
    have t2 := hB1 (mG * ((vt : Int) * qg_i a b g))
    have t3 := hB1 (dG * pA)
    have t4 := hB1 (mG * payG)
    have t5 : (dB - mB) * (dG * optPayCh 2 oB0 a b g) + mB * (dG * optPayCh 2 oB1 a b g) = mB * dG * payB := by
      have : (dB - mB) * (dG * optPayCh 2 oB0 a b g) + mB * (dG * optPayCh 2 oB1 a b g) =
          dG * ((dB - mB) * optPayCh 2 oB0 a b g + mB * optPayCh 2 oB1 a b g) := by
        rw [Int.mul_add]; congr 1 <;> ac_rfl
      rw [this, hpB]; ac_rfl
    simp only [Int.mul_sub, Int.mul_add] at t2 t3 t4 ⊢
    have a2 : dB * (mG * ((vt : Int) * qg_i a b g)) = dB * mG * ((vt : Int) * qg_i a b g) := by ac_rfl
    have a3 : dB * (dG * pA) = dB * dG * pA := by ac_rfl
    have a4 : dB * (mG * payG) = dB * mG * payG := by ac_rfl
    omega
  have stepA_p : (dA - mA) * (dB * dG * optPayCh 1 oA0 a b g) + mA * (dB * dG * optPayCh 1 oA1 a b g) =
      mA * dB * dG * payA := by
    have : (dA - mA) * (dB * dG * optPayCh 1 oA0 a b g) + mA * (dB * dG * optPayCh 1 oA1 a b g) =
        (dB * dG) * ((dA - mA) * optPayCh 1 oA0 a b g + mA * optPayCh 1 oA1 a b g) := by
      rw [Int.mul_add]; congr 1 <;> ac_rfl
    rw [this, hpA]; ac_rfl
  have stepA_al : ∀ (K : Int), (dA - mA) * (K * oA0.2.1) + mA * (K * oA1.2.1) = mA * K := by
    intro K
    have : (dA - mA) * (K * oA0.2.1) + mA * (K * oA1.2.1) = K * ((dA - mA) * oA0.2.1 + mA * oA1.2.1) := by
      rw [Int.mul_add]; congr 1 <;> ac_rfl
    rw [this, halA]; ac_rfl
  have finish_const : ∀ (K : Int),
      (dA - mA) * (K + dB * mG * ((vt : Int) * qg_i a b g) - (dB * dG * optPayCh 1 oA0 a b g + mB * dG * payB + dB * mG * payG)) +
      mA * (K + dB * mG * ((vt : Int) * qg_i a b g) - (dB * dG * optPayCh 1 oA1 a b g + mB * dG * payB + dB * mG * payG)) =
      dA * K + dA * dB * mG * ((vt : Int) * qg_i a b g) - (mA * dB * dG * payA + dA * mB * dG * payB + dA * dB * mG * payG) := by
    intro K
    have t1 := hA1 K
    have t2 := hA1 (dB * mG * ((vt : Int) * qg_i a b g))
    have t3 := hA1 (mB * dG * payB)
    have t4 := hA1 (dB * mG * payG)
    simp only [Int.mul_sub, Int.mul_add] at t1 t2 t3 t4 ⊢
    have a2 : dA * (dB * mG * ((vt : Int) * qg_i a b g)) = dA * dB * mG * ((vt : Int) * qg_i a b g) := by ac_rfl
    have a3 : dA * (mB * dG * payB) = dA * mB * dG * payB := by ac_rfl
    have a4 : dA * (dB * mG * payG) = dA * dB * mG * payG := by ac_rfl
    omega
  have finish_lin : ∀ (K : Int),
      (dA - mA) * (K * oA0.2.1 + dB * mG * ((vt : Int) * qg_i a b g) - (dB * dG * optPayCh 1 oA0 a b g + mB * dG * payB + dB * mG * payG)) +
      mA * (K * oA1.2.1 + dB * mG * ((vt : Int) * qg_i a b g) - (dB * dG * optPayCh 1 oA1 a b g + mB * dG * payB + dB * mG * payG)) =
      mA * K + dA * dB * mG * ((vt : Int) * qg_i a b g) - (mA * dB * dG * payA + dA * mB * dG * payB + dA * dB * mG * payG) := by
    intro K
    have t1 := stepA_al K
    have t2 := hA1 (dB * mG * ((vt : Int) * qg_i a b g))
    have t3 := hA1 (mB * dG * payB)
    have t4 := hA1 (dB * mG * payG)
    simp only [Int.mul_sub, Int.mul_add] at t2 t3 t4 ⊢
    have a2 : dA * (dB * mG * ((vt : Int) * qg_i a b g)) = dA * dB * mG * ((vt : Int) * qg_i a b g) := by ac_rfl
    have a3 : dA * (mB * dG * payB) = dA * mB * dG * payB := by ac_rfl
    have a4 : dA * (dB * mG * payG) = dA * dB * mG * payG := by ac_rfl
    omega
  rcases hmc with rfl | rfl | rfl
  · simp only [↓reduceIte]
    rw [stepB_const, stepB_const]
    have r1 : ∀ (al : Int), dB * dG * (al * ((vt : Int) * (qa_i a b g + qab_i a b g))) =
        (dB * dG * ((vt : Int) * (qa_i a b g + qab_i a b g))) * al := fun al => by ac_rfl
    rw [r1 oA0.2.1, r1 oA1.2.1, finish_lin]
    congr 1; rw [Int.mul_add (vt : Int) (mA * dB * dG * (qa_i a b g + qab_i a b g))]; congr 1 <;> ac_rfl
  · simp only [show (2 : Nat) ≠ 1 by decide, ↓reduceIte]
    rw [stepB_lin, stepB_lin, finish_const]
    congr 1; rw [Int.mul_add (vt : Int) (dA * mB * dG * (qb_i a b g + qab_i a b g))]; congr 1 <;> ac_rfl
  · simp only [show (3 : Nat) ≠ 1 by decide, show (3 : Nat) ≠ 2 by decide, ↓reduceIte]
    have hcomm : ∀ (x y z : Int), x * y * z = y * (x * z) := fun x y z => by ac_rfl
    rw [hcomm oA0.2.1 oB0.2.1, hcomm oA0.2.1 oB1.2.1, hcomm oA1.2.1 oB0.2.1, hcomm oA1.2.1 oB1.2.1]
    rw [stepB_lin, stepB_lin]
    have r1 : ∀ (al : Int), mB * dG * (al * ((vt : Int) * qab_i a b g)) =
        (mB * dG * ((vt : Int) * qab_i a b g)) * al := fun al => by ac_rfl
    rw [r1 oA0.2.1, r1 oA1.2.1, finish_lin]
    congr 1; rw [Int.mul_add (vt : Int) (mA * mB * dG * qab_i a b g)]; congr 1 <;> ac_rfl

/-- Helper: if `f w = 0` for all `w ∈ {1,2,3}` with `w ≠ t`, then `sumV f = if t = 0 then 0 else f t`. -/
theorem sumV_top_only (t : Nat) (ht : t ≤ 3) (f : Nat → Int)
    (h0 : ∀ w, 1 ≤ w → w ≤ 3 → w ≠ t → f w = 0) :
    sumV f = if t = 0 then 0 else f t := by
  have hc : t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 := by omega
  rcases hc with rfl | rfl | rfl | rfl
  · unfold sumV; rw [h0 1 (by omega) (by omega) (by omega), h0 2 (by omega) (by omega) (by omega),
                     h0 3 (by omega) (by omega) (by omega)]; simp
  · unfold sumV; rw [h0 2 (by omega) (by omega) (by omega), h0 3 (by omega) (by omega) (by omega)]; simp
  · unfold sumV; rw [h0 1 (by omega) (by omega) (by omega), h0 3 (by omega) (by omega) (by omega)]; simp
  · unfold sumV; rw [h0 1 (by omega) (by omega) (by omega), h0 2 (by omega) (by omega) (by omega)]; simp

/-- Collapse of `coalitionUtilScaled d26FullMech` onto the top bids `(a', b', g')`. -/
theorem d26_coalitionUtilScaled_eq (r f : BidList) (m v : Nat) (hgm : grid m v) :
    let P' := countBids (r ++ f)
    let F := countBids f
    let a := topV P' 1; let b := topV P' 2; let g := topV P' 3
    let mA : Int := if a = 0 then 0 else (F 1 a : Int)
    let mB : Int := if b = 0 then 0 else (F 2 b : Int)
    let mG : Int := if g = 0 then 0 else (F 3 g : Int)
    let dA : Int := if a = 0 then 1 else (P' 1 a : Int)
    let dB : Int := if b = 0 then 1 else (P' 2 b : Int)
    let dG : Int := if g = 0 then 1 else (P' 3 g : Int)
    let kA : Int := if a = 0 then chDenom P' 1 else chCof P' 1 a
    let kB : Int := if b = 0 then chDenom P' 2 else chCof P' 2 b
    let kG : Int := if g = 0 then chDenom P' 3 else chCof P' 3 g
    let K := kA * kB * kG
    1 ≤ K ∧
    allDenom P' = K * (dA * dB * dG) ∧
    coalitionUtilScaled d26FullMech r f m v =
      K * (
        (if m = 1 then (v : Int) * (mA * dB * dG * (qa_i a b g + qab_i a b g) + dA * dB * mG * qg_i a b g)
         else if m = 2 then (v : Int) * (dA * mB * dG * (qb_i a b g + qab_i a b g) + dA * dB * mG * qg_i a b g)
         else (v : Int) * (mA * mB * dG * qab_i a b g + dA * dB * mG * qg_i a b g))
        - (mA * dB * dG * mechTopPayCh P' 1 + dA * mB * dG * mechTopPayCh P' 2 + dA * dB * mG * mechTopPayCh P' 3)) := by
  intro P' F a b g mA mB mG dA dB dG kA kB kG K
  have ha3 := topV_le3 P' 1; have hb3 := topV_le3 P' 2; have hg3 := topV_le3 P' 3
  have hkA_pos : 1 ≤ kA := by dsimp only [kA]; split; exact chDenom_pos P' 1; exact chCof_pos P' 1 a
  have hkB_pos : 1 ≤ kB := by dsimp only [kB]; split; exact chDenom_pos P' 2; exact chCof_pos P' 2 b
  have hkG_pos : 1 ≤ kG := by dsimp only [kG]; split; exact chDenom_pos P' 3; exact chCof_pos P' 3 g
  have hK_pos : 1 ≤ K := by
    have hAB : 1 ≤ kA * kB := Int.mul_le_mul hkA_pos hkB_pos (by omega) (by omega)
    exact Int.mul_le_mul hAB hkG_pos (by omega) (by omega)
  have hD1 : chDenom P' 1 = kA * dA := by
    dsimp only [kA, dA]; by_cases h0 : a = 0
    · simp [h0]
    · have hp : P' 1 a > 0 := topV_pos_mem P' 1 (by omega)
      have hd : dPos P' 1 a = (P' 1 a : Int) := by unfold dPos; simp [show P' 1 a ≠ 0 by omega]
      simp only [h0, ↓reduceIte]; rw [← hd, Int.mul_comm, dPos_mul_chCof P' 1 a (by omega) ha3]
  have hD2 : chDenom P' 2 = kB * dB := by
    dsimp only [kB, dB]; by_cases h0 : b = 0
    · simp [h0]
    · have hp : P' 2 b > 0 := topV_pos_mem P' 2 (by omega)
      have hd : dPos P' 2 b = (P' 2 b : Int) := by unfold dPos; simp [show P' 2 b ≠ 0 by omega]
      simp only [h0, ↓reduceIte]; rw [← hd, Int.mul_comm, dPos_mul_chCof P' 2 b (by omega) hb3]
  have hD3 : chDenom P' 3 = kG * dG := by
    dsimp only [kG, dG]; by_cases h0 : g = 0
    · simp [h0]
    · have hp : P' 3 g > 0 := topV_pos_mem P' 3 (by omega)
      have hd : dPos P' 3 g = (P' 3 g : Int) := by unfold dPos; simp [show P' 3 g ≠ 0 by omega]
      simp only [h0, ↓reduceIte]; rw [← hd, Int.mul_comm, dPos_mul_chCof P' 3 g (by omega) hg3]
  have hallD : allDenom P' = K * (dA * dB * dG) := by
    unfold allDenom; rw [hD1, hD2, hD3]; dsimp only [K]; ac_rfl
  -- Collapse single-channel sums via `sumV_top_only` (zero heartbeat blowup!)
  have hsumX1 : sumV (fun x => (F 1 x : Int) * chCof P' 1 x * d26FullMech.X (r ++ f) 1 x) =
      kA * mA * (qa_i a b g + qab_i a b g) := by
    rw [sumV_top_only a ha3 _ (fun w _ _ hne => by
      have hw : w ≠ topV (countBids (r ++ f)) 1 := hne
      unfold d26FullMech mech12_13; dsimp only; simp [hw])]
    by_cases h0 : a = 0
    · simp [h0, mA]
    · have hap : a > 0 := by omega
      simp only [h0, ↓reduceIte, kA, mA, d26FullMech, mech12_13]
      dsimp only [P', a, b, g] at hap ⊢
      simp only [hap, and_self, ↓reduceIte]; ac_rfl
  have hsumX2 : sumV (fun x => (F 2 x : Int) * chCof P' 2 x * d26FullMech.X (r ++ f) 2 x) =
      kB * mB * (qb_i a b g + qab_i a b g) := by
    rw [sumV_top_only b hb3 _ (fun w _ _ hne => by
      have hw : w ≠ topV (countBids (r ++ f)) 2 := hne
      unfold d26FullMech mech12_13; dsimp only; simp [hw])]
    by_cases h0 : b = 0
    · simp [h0, mB]
    · have hbp : b > 0 := by omega
      simp only [h0, ↓reduceIte, kB, mB, d26FullMech, mech12_13]
      dsimp only [P', a, b, g] at hbp ⊢
      simp only [show (2 : Nat) ≠ 1 by decide, false_and, hbp, and_self, ↓reduceIte]; ac_rfl
  have hsumX3 : sumV (fun x => (F 3 x : Int) * chCof P' 3 x * d26FullMech.X (r ++ f) 3 x) =
      kG * mG * qg_i a b g := by
    rw [sumV_top_only g hg3 _ (fun w _ _ hne => by
      have hw : w ≠ topV (countBids (r ++ f)) 3 := hne
      unfold d26FullMech mech12_13; dsimp only; simp [hw])]
    by_cases h0 : g = 0
    · simp [h0, mG]
    · have hgp : g > 0 := by omega
      simp only [h0, ↓reduceIte, kG, mG, d26FullMech, mech12_13]
      dsimp only [P', a, b, g] at hgp ⊢
      simp only [show (3 : Nat) ≠ 1 by decide, show (3 : Nat) ≠ 2 by decide, false_and, hgp, and_self, ↓reduceIte]; ac_rfl
  have hsumY : sumV (fun x => sumV (fun y =>
      (F 1 x : Int) * chCof P' 1 x * (F 2 y : Int) * chCof P' 2 y * d26FullMech.Y (r ++ f) x y)) =
      kA * kB * mA * mB * qab_i a b g := by
    rw [sumV_top_only a ha3 _ (fun x _ _ hne => by
      have hx : x ≠ topV (countBids (r ++ f)) 1 := hne
      apply sumV_zero <;> (unfold d26FullMech mech12_13; dsimp only; simp [hx]))]
    by_cases ha0 : a = 0
    · simp [ha0, mA]
    · simp only [ha0, ↓reduceIte]
      rw [sumV_top_only b hb3 _ (fun y _ _ hne => by
        have hy : y ≠ topV (countBids (r ++ f)) 2 := hne
        unfold d26FullMech mech12_13; dsimp only; simp [hy])]
      by_cases hb0 : b = 0
      · simp [hb0, mB]
      · have hap : a > 0 := by omega
        have hbp : b > 0 := by omega
        simp only [ha0, hb0, ↓reduceIte, kA, kB, mA, mB, d26FullMech, mech12_13]
        dsimp only [P', a, b, g] at hap hbp ⊢
        simp only [hap, hbp, and_self, ↓reduceIte]; ac_rfl
  have hsumP1 : sumV (fun x => (F 1 x : Int) * chCof P' 1 x * d26FullMech.Pay (r ++ f) 1 x) =
      kA * mA * mechTopPayCh P' 1 := by
    rw [sumV_top_only a ha3 _ (fun w _ _ hne => by
      have hw : w ≠ topV (countBids (r ++ f)) 1 := hne
      unfold d26FullMech mech12_13; dsimp only; simp [hw])]
    by_cases h0 : a = 0
    · simp [h0, mA]
    · have hap : a > 0 := by omega
      simp only [h0, ↓reduceIte, kA, mA, d26FullMech, mechTopPayCh]
      dsimp only [P', a] at hap ⊢
      simp only [hap, ↓reduceIte]; ac_rfl
  have hsumP2 : sumV (fun x => (F 2 x : Int) * chCof P' 2 x * d26FullMech.Pay (r ++ f) 2 x) =
      kB * mB * mechTopPayCh P' 2 := by
    rw [sumV_top_only b hb3 _ (fun w _ _ hne => by
      have hw : w ≠ topV (countBids (r ++ f)) 2 := hne
      unfold d26FullMech mech12_13; dsimp only; simp [hw])]
    by_cases h0 : b = 0
    · simp [h0, mB]
    · have hbp : b > 0 := by omega
      simp only [h0, ↓reduceIte, kB, mB, d26FullMech, mechTopPayCh]
      dsimp only [P', b] at hbp ⊢
      simp only [hbp, ↓reduceIte]; ac_rfl
  have hsumP3 : sumV (fun x => (F 3 x : Int) * chCof P' 3 x * d26FullMech.Pay (r ++ f) 3 x) =
      kG * mG * mechTopPayCh P' 3 := by
    rw [sumV_top_only g hg3 _ (fun w _ _ hne => by
      have hw : w ≠ topV (countBids (r ++ f)) 3 := hne
      unfold d26FullMech mech12_13; dsimp only; simp [hw])]
    by_cases h0 : g = 0
    · simp [h0, mG]
    · have hgp : g > 0 := by omega
      simp only [h0, ↓reduceIte, kG, mG, d26FullMech, mechTopPayCh]
      dsimp only [P', g] at hgp ⊢
      simp only [hgp, ↓reduceIte]; ac_rfl
  refine ⟨hK_pos, hallD, ?_⟩
  unfold coalitionUtilScaled; dsimp only [P', F]
  rw [hsumX1, hsumX2, hsumX3, hsumY, hsumP1, hsumP2, hsumP3, hD1, hD2, hD3]
  dsimp only [K]
  have hwinA : (kB * dB) * (kG * dG) * (kA * mA * (qa_i a b g + qab_i a b g)) =
      (kA * kB * kG) * (mA * dB * dG * (qa_i a b g + qab_i a b g)) := by ac_rfl
  have hwinB : (kA * dA) * (kG * dG) * (kB * mB * (qb_i a b g + qab_i a b g)) =
      (kA * kB * kG) * (dA * mB * dG * (qb_i a b g + qab_i a b g)) := by ac_rfl
  have hwinG : (kA * dA) * (kB * dB) * (kG * mG * qg_i a b g) =
      (kA * kB * kG) * (dA * dB * mG * qg_i a b g) := by ac_rfl
  have hwinAB : (kG * dG) * (kA * kB * mA * mB * qab_i a b g) =
      (kA * kB * kG) * (mA * mB * dG * qab_i a b g) := by ac_rfl
  have hpayA : (kB * dB) * (kG * dG) * (kA * mA * mechTopPayCh P' 1) =
      (kA * kB * kG) * (mA * dB * dG * mechTopPayCh P' 1) := by ac_rfl
  have hpayB : (kA * dA) * (kG * dG) * (kB * mB * mechTopPayCh P' 2) =
      (kA * kB * kG) * (dA * mB * dG * mechTopPayCh P' 2) := by ac_rfl
  have hpayG : (kA * dA) * (kB * dB) * (kG * mG * mechTopPayCh P' 3) =
      (kA * kB * kG) * (dA * dB * mG * mechTopPayCh P' 3) := by ac_rfl
  rw [hwinA, hwinB, hwinG, hwinAB, hpayA, hpayB, hpayG]
  have hfac : ∀ (k v0 x y p1 p2 p3 : Int),
      v0 * (k * x + k * y) - (k * p1 + k * p2 + k * p3) =
      k * (v0 * (x + y) - (p1 + p2 + p3)) := by
    intro k v0 x y p1 p2 p3
    rw [← Int.mul_add k x y, ← Int.mul_add k p1 p2, ← Int.mul_add k (p1 + p2) p3,
        Int.mul_left_comm v0 k (x + y), ← Int.mul_sub]
  have hmc : m = 1 ∨ m = 2 ∨ m = 3 := by unfold grid at hgm; omega
  rcases hmc with rfl | rfl | rfl
  · simp only [↓reduceIte]; exact hfac ..
  · simp only [show (2 : Nat) ≠ 1 by decide, ↓reduceIte]; exact hfac ..
  · simp only [show (3 : Nat) ≠ 1 by decide, show (3 : Nat) ≠ 2 by decide, ↓reduceIte]; exact hfac ..

/--
  MAIN THEOREM (ALL-K FNP) — `d26FullMech_isFNP_allK`:
  The 64-state D = 26 lottery `d26FullMech` is FALSE-NAME-PROOF FOR EVERY SPLIT ARITY `1 -> k`
  (`∀ k = f.length >= 1`), EVERY rival count `n >= 0`, EVERY rival profile `r`, and EVERY true type `(m, v)`!
  Proved directly from the full 3-channel `{0,1}^3` hypercube corner certificate (`corner_le_uTrue`)
  and multilinear convexity (`conv_comb_le`) — ZERO sorry, ZERO native_decide!
-/
theorem d26FullMech_isFNP_allK : IsFNP_allK d26FullMech := by
  intro r f m v hgm _hr _hf
  dsimp only
  let bs := (bundleOf m, v) :: r
  let R := countBids r
  let F := countBids f
  let P' := countBids (r ++ f)
  have hP'_add : P' = (fun x y => R x y + F x y) := by
    funext x y; exact countBids_append r f x y
  have hcoll := d26_coalitionUtilScaled_eq r f m v hgm
  dsimp only at hcoll
  rcases hcoll with ⟨hKpos, hallD, hcu_eq⟩
  -- Apply `channel_corner_pair` on channels 1, 2, 3
  rcases channel_corner_pair R F 1 (by omega) (by omega) with
    ⟨oA0, oA1, hA0m, hA1m, ha0, ha1, hmA0, hmAd, hdA1, halA, hpA⟩
  rcases channel_corner_pair R F 2 (by omega) (by omega) with
    ⟨oB0, oB1, hB0m, hB1m, hb0, hb1, hmB0, hmBd, hdB1, halB, hpB⟩
  rcases channel_corner_pair R F 3 (by omega) (by omega) with
    ⟨oG0, oG1, hG0m, hG1m, hg0, hg1, hmG0, hmGd, hdG1, halG, hpG⟩
  rw [← hP'_add] at ha0 ha1 hb0 hb1 hg0 hg1 hmA0 hmAd hdA1 halA hpA hmB0 hmBd hdB1 halB hpB hmG0 hmGd hdG1 halG hpG
  have haR := topV_le3 R 1; have hbR := topV_le3 R 2; have hgR := topV_le3 R 3
  let ut := uTrueOf (topV R 1) (topV R 2) (topV R 3) m v
  -- All 8 corners <= ut via full 3-channel `corner_le_uTrue`!
  have c000 : evalCorner m v oA0 oB0 oG0 ≤ ut := corner_le_uTrue haR hbR hgR ⟨hgm.1, hgm.2.1⟩ ⟨hgm.2.2.1, hgm.2.2.2⟩ hA0m hB0m hG0m
  have c001 : evalCorner m v oA0 oB0 oG1 ≤ ut := corner_le_uTrue haR hbR hgR ⟨hgm.1, hgm.2.1⟩ ⟨hgm.2.2.1, hgm.2.2.2⟩ hA0m hB0m hG1m
  have c010 : evalCorner m v oA0 oB1 oG0 ≤ ut := corner_le_uTrue haR hbR hgR ⟨hgm.1, hgm.2.1⟩ ⟨hgm.2.2.1, hgm.2.2.2⟩ hA0m hB1m hG0m
  have c011 : evalCorner m v oA0 oB1 oG1 ≤ ut := corner_le_uTrue haR hbR hgR ⟨hgm.1, hgm.2.1⟩ ⟨hgm.2.2.1, hgm.2.2.2⟩ hA0m hB1m hG1m
  have c100 : evalCorner m v oA1 oB0 oG0 ≤ ut := corner_le_uTrue haR hbR hgR ⟨hgm.1, hgm.2.1⟩ ⟨hgm.2.2.1, hgm.2.2.2⟩ hA1m hB0m hG0m
  have c101 : evalCorner m v oA1 oB0 oG1 ≤ ut := corner_le_uTrue haR hbR hgR ⟨hgm.1, hgm.2.1⟩ ⟨hgm.2.2.1, hgm.2.2.2⟩ hA1m hB0m hG1m
  have c110 : evalCorner m v oA1 oB1 oG0 ≤ ut := corner_le_uTrue haR hbR hgR ⟨hgm.1, hgm.2.1⟩ ⟨hgm.2.2.1, hgm.2.2.2⟩ hA1m hB1m hG0m
  have c111 : evalCorner m v oA1 oB1 oG1 ≤ ut := corner_le_uTrue haR hbR hgR ⟨hgm.1, hgm.2.1⟩ ⟨hgm.2.2.1, hgm.2.2.2⟩ hA1m hB1m hG1m
  -- 3-step convex combination bound
  have g00 := conv_comb_le _ _ ut _ _ hmG0 hmGd c000 c001
  have g01 := conv_comb_le _ _ ut _ _ hmG0 hmGd c010 c011
  have g10 := conv_comb_le _ _ ut _ _ hmG0 hmGd c100 c101
  have g11 := conv_comb_le _ _ ut _ _ hmG0 hmGd c110 c111
  have b0 := conv_comb_le _ _ _ _ _ hmB0 hmBd g00 g01
  have b1 := conv_comb_le _ _ _ _ _ hmB0 hmBd g10 g11
  have a0 := conv_comb_le _ _ _ _ _ hmA0 hmAd b0 b1
  have hweq := weighted8_evalCorner m v (topV P' 1) (topV P' 2) (topV P' 3) ⟨hgm.1, hgm.2.1⟩
    oA0 oA1 oB0 oB1 oG0 oG1 _ _ _ _ _ _ (mechTopPayCh P' 1) (mechTopPayCh P' 2) (mechTopPayCh P' 3)
    ha0 ha1 hb0 hb1 hg0 hg1 halA halB halG hpA hpB hpG
  dsimp only at hweq
  rw [hweq] at a0
  have hr_assoc : (if topV P' 1 = 0 then (1 : Int) else (P' 1 (topV P' 1) : Int)) *
      ((if topV P' 2 = 0 then (1 : Int) else (P' 2 (topV P' 2) : Int)) *
       ((if topV P' 3 = 0 then (1 : Int) else (P' 3 (topV P' 3) : Int)) * ut)) =
      ((if topV P' 1 = 0 then (1 : Int) else (P' 1 (topV P' 1) : Int)) *
       (if topV P' 2 = 0 then (1 : Int) else (P' 2 (topV P' 2) : Int)) *
       (if topV P' 3 = 0 then (1 : Int) else (P' 3 (topV P' 3) : Int))) * ut := by
    simp only [Int.mul_assoc]
  rw [hr_assoc] at a0
  -- Multiply by positive cofactor `K` to recover `coalitionUtilScaled <= allDenom P' * ut`
  have hscaled : coalitionUtilScaled d26FullMech r f m v ≤ allDenom P' * ut := by
    have hmul := Int.mul_le_mul_of_nonneg_left a0 (Int.le_trans (by decide : (0 : Int) ≤ 1) hKpos)
    dsimp only [P', F] at hmul
    rw [← hcu_eq, ← Int.mul_assoc, ← hallD] at hmul
    exact hmul
  -- Connect `U_full d26FullMech bs m v` and `countBids bs m v` to `ut` via `mech_U_eq_uTrue`!
  have hbs_pos : countBids bs m v ≥ 1 := by
    dsimp only [bs]; rw [countBids_cons, chOf_bundleOf m hgm.1 hgm.2.1]; simp
  have hrem_eq : rem1 (countBids bs) m v = R := by
    funext x y; unfold rem1; dsimp only [bs]; rw [countBids_cons]
    by_cases hxy : x = m ∧ y = v
    · rcases hxy with ⟨hx, hy⟩
      rw [hx, hy, chOf_bundleOf m hgm.1 hgm.2.1]; simp [R]
    · have hneq : ¬(chOf (bundleOf m) = x ∧ v = y) := by
        rw [chOf_bundleOf m hgm.1 hgm.2.1]; intro ⟨h1, h2⟩; exact hxy ⟨h1.symm, h2.symm⟩
      simp [hxy, hneq, R]
  have hmu := mech_U_eq_uTrue (countBids bs) m v hgm hbs_pos
  dsimp only at hmu
  rw [hrem_eq] at hmu
  have hUeq : U_full d26FullMech bs m v = ut := hmu.1
  rw [hUeq]
  by_cases hgt : v > topV R m
  · have hc1 : countBids bs m v = 1 := hmu.2.1 hgt
    rw [hc1]; simp only [Int.ofNat_one, Int.one_mul]; exact hscaled
  · have hu0 : ut = 0 := by rw [← hUeq]; exact hmu.2.2 (by omega)
    rw [hu0] at hscaled ⊢
    simp only [Int.mul_zero] at hscaled ⊢
    have hnn : (0 : Int) ≤ (countBids bs m v : Int) := by omega
    have := Int.mul_le_mul_of_nonneg_left hscaled hnn
    simpa using this

/--
  STRENGTHENED UNIVERSAL SOUNDNESS: `d26FullMech` obeys universal `IsSym`, `IsFeas`, `IsNPT`,
  `IsIR`, `IsDSIC`, `IsFNP` (`1 -> 2`), AND arbitrary-arity `IsFNP_allK` (`∀ k >= 1`), while
  achieving `13 * E[W] >= 12 * OPT * D` on every valid bid list `n >= 2`!
-/
theorem d26_mech_universal_sound_allK :
    IsSym d26FullMech ∧
    IsFeas d26FullMech ∧
    IsNPT d26FullMech ∧
    IsIR d26FullMech ∧
    IsDSIC d26FullMech ∧
    IsFNP d26FullMech ∧
    IsFNP_allK d26FullMech ∧
    (∀ bs : BidList, validBidList bs →
      13 * W_full d26FullMech bs ≥ 12 * opt_full bs * d26FullMech.D) :=
  ⟨d26_mech_universal_sound.1, d26_mech_universal_sound.2.1, d26_mech_universal_sound.2.2.1,
   d26_mech_universal_sound.2.2.2.1, d26_mech_universal_sound.2.2.2.2.1,
   d26_mech_universal_sound.2.2.2.2.2.1, d26FullMech_isFNP_allK,
   d26_mech_universal_sound.2.2.2.2.2.2⟩

theorem universal_m2_V3_fnp_pinch :
    (IsSym d26FullMech ∧ IsFeas d26FullMech ∧ IsNPT d26FullMech ∧ IsIR d26FullMech ∧
     IsDSIC d26FullMech ∧ IsFNP d26FullMech ∧ IsFNP_allK d26FullMech ∧
     ∀ bs : BidList, validBidList bs →
       13 * W_full d26FullMech bs ≥ 12 * opt_full bs * d26FullMech.D) ∧
    (∀ M : FullMechanism, IsSym M → IsFeas M → IsNPT M → IsIR M → IsDSIC M → IsFNP M →
      (∀ N : Nat, N ≥ 3 →
        ∃ bs : BidList, validBidList bs ∧ bs.length ≤ N ∧
          U_den N * W_full M bs ≤ U_num N * opt_full bs * M.D) ∧
      (U_num 3 = 34 ∧ U_den 3 = 35 ∧ U_num 4 = 58 ∧ U_den 4 = 61) ∧
      (∀ epsNum epsDen : Int, epsNum > 0 → epsDen > 0 →
        ∃ N : Nat, N ≥ 3 ∧
          ∃ bs : BidList, validBidList bs ∧ bs.length ≤ N ∧
            (13 * epsDen) * W_full M bs ≤ (12 * epsDen + 13 * epsNum) * opt_full bs * M.D)) :=
  ⟨d26_mech_universal_sound_allK, farkas_ub_universal⟩

-- ============================================================================
-- 6B. COMPANION THEOREM: REAL-VALUED UPPER BOUND OVER `RealR := Nat → Nat`
--     (ZERO COMMON INTEGER DENOMINATOR `D`, MATCHING `assassin_spec.lean`!)
-- ============================================================================

/-- Nonnegative real numbers represented as Cauchy sequences `x : Nat → Nat`
    (`x k / k <= value <= (x k + 1) / k`), imposing NO common denominator `D`. -/
abbrev RealR := Nat → Nat

def regularR (x : RealR) : Prop := ∀ i j : Nat, x i * j ≤ (x j + 1) * i

/-- Limiting inequality `x <= y` on `RealR`: for every `e : Nat`, eventually `e * x k <= e * y k + k`. -/
def leR (x y : RealR) : Prop := ∀ e : Nat, ∃ K : Nat, ∀ k ≥ K, e * x k ≤ e * y k + k

def sumVN (f : Nat → Nat) : Nat := f 1 + f 2 + f 3

/-- Real-valued randomized mechanism over arbitrary `RealR := Nat → Nat` (NO common denominator `D`!). -/
structure RealRandMech where
  X   : Prof → Nat → Nat → RealR
  Pay : Prof → Nat → Nat → RealR
  Y   : Prof → Nat → Nat → RealR

def W_real (M : RealRandMech) (P : Prof) : RealR := fun k =>
  sumVN (fun v => v * M.X P 1 v k) +
  sumVN (fun v => v * M.X P 2 v k) +
  sumVN (fun v => v * M.X P 3 v k)

def covvN (m' m v : Nat) : Nat := if m' = m ∨ m' = 3 then v else 0

/-- Real-valued axioms on `RealRandMech` (cross-added in `Nat` to avoid truncated subtraction,
    using `leR` with ZERO common denominator `D`). -/
structure RealAxioms (M : RealRandMech) : Prop where
  regW    : ∀ P, regularR (W_real M P)
  supp    : ∀ P m v, P m v = 0 → ∀ k, M.X P m v k = 0 ∧ M.Pay P m v k = 0
  ysupp   : ∀ P a b, P 1 a = 0 ∨ P 2 b = 0 → ∀ k, M.Y P a b k = 0
  feas    : ∀ P, leR (fun k => sumVN (fun v => M.X P 1 v k) + sumVN (fun v => M.X P 2 v k) + sumVN (fun v => M.X P 3 v k))
                     (fun k => k + sumVN (fun a => sumVN (fun b => M.Y P a b k)))
  yA      : ∀ P a, leR (fun k => sumVN (fun b => M.Y P a b k)) (fun k => M.X P 1 a k)
  yB      : ∀ P b, leR (fun k => sumVN (fun a => M.Y P a b k)) (fun k => M.X P 2 b k)
  ir      : ∀ P m v, leR (fun k => M.Pay P m v k) (fun k => v * M.X P m v k)
  dsic    : ∀ P P' m v m' v', grid m v → grid m' v' → P m v ≥ 1 → IsDev1 P m v m' v' P' →
              leR (fun k => P m v * (covvN m' m v * M.X P' m' v' k) + P' m' v' * M.Pay P m v k)
                  (fun k => P' m' v' * (v * M.X P m v k) + P m v * M.Pay P' m' v' k)
  fnpSame : ∀ P P'' m v m1 v1, grid m v → grid m1 v1 → P m v ≥ 1 → IsDev2 P m v m1 v1 m1 v1 P'' →
              leR (fun k => P m v * (2 * covvN m1 m v * M.X P'' m1 v1 k) + P'' m1 v1 * M.Pay P m v k)
                  (fun k => P'' m1 v1 * (v * M.X P m v k) + P m v * (2 * M.Pay P'' m1 v1 k))
  fnpDiff : ∀ P P'' m v m1 v1 m2 v2, grid m v → grid m1 v1 → grid m2 v2 → P m v ≥ 1 →
              ¬ (m1 = m2 ∧ v1 = v2) → IsDev2 P m v m1 v1 m2 v2 P'' →
              leR (fun k => P m v * (P'' m2 v2 * covvN m1 m v * M.X P'' m1 v1 k +
                                     P'' m1 v1 * covvN m2 m v * M.X P'' m2 v2 k +
                                     (if m = 3 ∧ m1 = 1 ∧ m2 = 2 then v * M.Y P'' v1 v2 k else 0)) +
                            P'' m1 v1 * P'' m2 v2 * M.Pay P m v k)
                  (fun k => P'' m1 v1 * P'' m2 v2 * (v * M.X P m v k) +
                            P m v * (P'' m2 v2 * M.Pay P'' m1 v1 k + P'' m1 v1 * M.Pay P'' m2 v2 k))

/-- If `w` is `regularR` and `¬ leR (a * w) (b * k)`, then for some `e >= 1`,
    eventually for ALL `k >= K`, `(2*e) * a * w k > (2*e) * b * k + k`. -/
theorem not_leR_regular_eventually (w : RealR) (a b : Nat) (hw : regularR w) (_ha : a ≥ 1)
    (hnot : ¬ leR (fun k => a * w k) (fun k => b * k)) :
    ∃ e K : Nat, e ≥ 1 ∧ ∀ k ≥ K, e * (a * w k) > e * (b * k) + k := by
  have hex : ∃ e0 : Nat, ∀ K : Nat, ∃ k ≥ K, e0 * (a * w k) > e0 * (b * k) + k := by
    apply Classical.byContradiction
    intro hall
    apply hnot
    intro e0
    apply Classical.byContradiction
    intro hno
    apply hall
    refine ⟨e0, fun K => ?_⟩
    apply Classical.byContradiction
    intro hnone
    apply hno
    refine ⟨K, fun k hk => ?_⟩
    apply Classical.byContradiction
    intro hlt
    exact hnone ⟨k, hk, Nat.lt_of_not_ge hlt⟩
  rcases hex with ⟨e0, hinf⟩
  have he0 : e0 ≥ 1 := by
    by_cases h0 : e0 = 0
    · subst h0; rcases hinf 1 with ⟨k, hk, hgt⟩; simp at hgt
    · omega
  let K0 := 2 * e0 * a + 1
  rcases hinf K0 with ⟨k0, hk0, hgt0⟩
  have hk0_pos : k0 > 0 := by omega
  refine ⟨2 * e0, 2 * e0 * a + 1, by omega, fun k hk => ?_⟩
  have hreg := hw k0 k
  -- Multiply `w k0 * k <= (w k + 1) * k0` by `e0 * a`
  have h1 : e0 * a * (w k0 * k) ≤ e0 * a * ((w k + 1) * k0) := Nat.mul_le_mul_left (e0 * a) hreg
  have h2 : e0 * a * (w k0 * k) = (e0 * (a * w k0)) * k := by ac_rfl
  have h3 : (e0 * (b * k0) + k0) * k < (e0 * (a * w k0)) * k :=
    Nat.mul_lt_mul_of_pos_right hgt0 (by omega)
  have h4 : (e0 * (b * k0) + k0) * k = (e0 * (b * k) + k) * k0 := by
    rw [Nat.add_mul, Nat.add_mul]; congr 1 <;> ac_rfl
  have h5 : e0 * a * ((w k + 1) * k0) = (e0 * (a * w k) + e0 * a) * k0 := by
    rw [Nat.add_mul, Nat.mul_add, Nat.one_mul, Nat.add_mul]; congr 1 <;> ac_rfl
  rw [h2] at h1; rw [h4] at h3; rw [h5] at h1
  have h6 : (e0 * (b * k) + k) * k0 < (e0 * (a * w k) + e0 * a) * k0 := Nat.lt_of_lt_of_le h3 h1
  have h7 : e0 * (b * k) + k < e0 * (a * w k) + e0 * a := Nat.lt_of_mul_lt_mul_right h6
  have h8 : 2 * (e0 * (b * k) + k) < 2 * (e0 * (a * w k) + e0 * a) := by omega
  have h9 : 2 * e0 * (b * k) + k + k = 2 * (e0 * (b * k) + k) := by
    rw [Nat.mul_add, Nat.mul_assoc]; omega
  have h10 : 2 * e0 * (a * w k) + 2 * e0 * a = 2 * (e0 * (a * w k) + e0 * a) := by
    rw [Nat.mul_add, Nat.mul_assoc, Nat.mul_assoc]
  omega

/-- Slack-tolerant chain telescoping for real-valued `leR` inequalities. -/
theorem chain_agg_slack (s : Nat → Int) (δ : Int) (hδ : δ ≥ 0) :
    ∀ m : Nat, (∀ j : Nat, j < m → ((j : Int) + 3) * s j + δ ≥ 2 * ((j : Int) + 2) * s (j + 1)) →
      ((m : Int) + 2) * s 0 + ((m : Int) + 2) * (2 ^ (m + 1) : Int) * δ ≥ (2 ^ (m + 1) : Int) * s m
  | 0, _ => by
    have h : (2 ^ (0 + 1) : Int) = 2 := rfl
    rw [h]; simp; omega
  | k + 1, hstep => by
    have hih := chain_agg_slack s δ hδ k (fun j hj => hstep j (Nat.lt_succ_of_lt hj))
    have hlast := hstep k (Nat.lt_succ_self k)
    have hp : (2 ^ (k + 1) : Int) > 0 := pow2_pos (k + 1)
    have h1 : ((k : Int) + 3) * (((k : Int) + 2) * s 0 + ((k : Int) + 2) * (2 ^ (k + 1) : Int) * δ) ≥
              ((k : Int) + 3) * ((2 ^ (k + 1) : Int) * s k) :=
      Int.mul_le_mul_of_nonneg_left hih (by omega)
    have h2 : (2 ^ (k + 1) : Int) * (((k : Int) + 3) * s k + δ) ≥
              (2 ^ (k + 1) : Int) * (2 * ((k : Int) + 2) * s (k + 1)) :=
      Int.mul_le_mul_of_nonneg_left hlast (Int.le_of_lt hp)
    have e1 : ((k : Int) + 3) * ((2 ^ (k + 1) : Int) * s k) = (2 ^ (k + 1) : Int) * (((k : Int) + 3) * s k) := by ac_rfl
    have e2 : (2 ^ (k + 1) : Int) * (2 * ((k : Int) + 2) * s (k + 1)) =
              ((k : Int) + 2) * ((2 ^ (k + 1 + 1) : Int) * s (k + 1)) := by
      rw [Int.pow_succ (2 : Int) (k + 1)]; ac_rfl
    have hadd_le : (2 ^ (k + 1) : Int) * δ ≤ ((k : Int) + 3) * (((k : Int) + 2) * (2 ^ (k + 1) : Int) * δ) := by
      have hk6 : (1 : Int) ≤ ((k : Int) + 3) * ((k : Int) + 2) := by
        have h1' : (1 : Int) ≤ (k : Int) + 3 := by omega
        have h2' : (1 : Int) ≤ (k : Int) + 2 := by omega
        exact Int.mul_le_mul h1' h2' (by omega) (by omega)
      have hpd : (0 : Int) ≤ (2 ^ (k + 1) : Int) * δ := Int.mul_nonneg (Int.le_of_lt hp) hδ
      have hm := Int.mul_le_mul_of_nonneg_right hk6 hpd
      simp only [Int.one_mul] at hm
      have he : ((k : Int) + 3) * ((k : Int) + 2) * ((2 ^ (k + 1) : Int) * δ) =
                ((k : Int) + 3) * (((k : Int) + 2) * (2 ^ (k + 1) : Int) * δ) := by ac_rfl
      rw [← he]; exact hm
    have hcomb : ((k : Int) + 2) * ((2 ^ (k + 1 + 1) : Int) * s (k + 1)) ≤
        ((k : Int) + 2) * (((k : Int) + 3) * s 0 + ((k : Int) + 3) * (2 ^ (k + 1 + 1) : Int) * δ) := by
      have h2' : (2 ^ (k + 1) : Int) * (((k : Int) + 3) * s k) + (2 ^ (k + 1) : Int) * δ ≥
                 ((k : Int) + 2) * ((2 ^ (k + 1 + 1) : Int) * s (k + 1)) := by
        rw [Int.mul_add] at h2; rw [← e2]; exact h2
      have h1' : ((k : Int) + 3) * (((k : Int) + 2) * s 0) +
                 ((k : Int) + 3) * (((k : Int) + 2) * (2 ^ (k + 1) : Int) * δ) ≥
                 (2 ^ (k + 1) : Int) * (((k : Int) + 3) * s k) := by
        rw [Int.mul_add] at h1; rw [← e1]; exact h1
      have hL1 : ((k : Int) + 3) * (((k : Int) + 2) * s 0) = ((k : Int) + 2) * (((k : Int) + 3) * s 0) := by ac_rfl
      have hL2 : ((k : Int) + 3) * (((k : Int) + 2) * (2 ^ (k + 1) : Int) * δ) +
                 ((k : Int) + 3) * (((k : Int) + 2) * (2 ^ (k + 1) : Int) * δ) =
                 ((k : Int) + 2) * (((k : Int) + 3) * (2 ^ (k + 1 + 1) : Int) * δ) := by
        rw [Int.pow_succ (2 : Int) (k + 1)]
        have hmul2 : ∀ x : Int, x + x = x * 2 := fun x => by omega
        rw [hmul2]; ac_rfl
      rw [Int.mul_add]; omega
    have h4 := Int.le_of_mul_le_mul_left hcomb (by omega : (0 : Int) < (k : Int) + 2)
    have hc : ((k + 1 : Nat) : Int) + 2 = (k : Int) + 3 := by omega
    rw [hc]; exact h4

/-- Slack-tolerant Farkas contradiction core (`farkas_core` generalized to additive rounding slack `δ`). -/
theorem farkas_core_slack
    (N : Nat) (D δ μ : Int) (hδ : δ ≥ 0)
    (qA0 qB0 qAB0 qG0 pA0 : Int) (hqA0 : qA0 + δ ≥ 0) (hsim0 : qA0 + qB0 + qAB0 + qG0 ≤ D + δ)
    (heff0 : (9 + 26 * (2 ^ (N - 3) : Int)) * (1 * qA0 + 3 * qB0 + 4 * qAB0 + 3 * qG0)
             ≥ (10 + 24 * (2 ^ (N - 3) : Int)) * 4 * D + μ)
    (hirA0 : pA0 ≤ 1 * (qA0 + qAB0) + δ)
    (qA1 qB1 qAB1 qG1 pA1 : Int) (hqA1 : qA1 + δ ≥ 0) (hsim1 : qA1 + qB1 + qAB1 + qG1 ≤ D + δ)
    (heff1 : (9 + 26 * (2 ^ (N - 3) : Int)) * (2 * qA1 + 3 * qB1 + 5 * qAB1 + 3 * qG1)
             ≥ (10 + 24 * (2 ^ (N - 3) : Int)) * 5 * D + μ)
    (qA2 qB2 qAB2 qG2 pB2 : Int) (hqB2 : qB2 + δ ≥ 0) (hsim2 : qA2 + qB2 + qAB2 + qG2 ≤ D + δ)
    (heff2 : (9 + 26 * (2 ^ (N - 3) : Int)) * (3 * qA2 + 1 * qB2 + 4 * qAB2 + 3 * qG2)
             ≥ (10 + 24 * (2 ^ (N - 3) : Int)) * 4 * D + μ)
    (hirB2 : pB2 ≤ 1 * (qB2 + qAB2) + δ)
    (qA3 qB3 qAB3 qG3 pB3 : Int) (hqB3 : qB3 + δ ≥ 0) (hsim3 : qA3 + qB3 + qAB3 + qG3 ≤ D + δ)
    (heff3 : (9 + 26 * (2 ^ (N - 3) : Int)) * (3 * qA3 + 2 * qB3 + 5 * qAB3 + 3 * qG3)
             ≥ (10 + 24 * (2 ^ (N - 3) : Int)) * 5 * D + μ)
    (qA4 qB4 qAB4 qG4 pA4 pB4 : Int) (hqG4 : qG4 ≥ 0) (hsim4 : qA4 + qB4 + qAB4 + qG4 ≤ D + δ)
    (qS5 qG5 pS5 qS7 qG7 pS7 : Int) (hpS5 : pS5 ≥ 0) (hpS7 : pS7 ≥ 0)
    (hsim5 : qS5 + qG5 ≤ D + δ)
    (heff5 : (9 + 26 * (2 ^ (N - 3) : Int)) * (1 * qS5 + 3 * qG5) ≥ (10 + 24 * (2 ^ (N - 3) : Int)) * 3 * D + μ)
    (hsim7 : qS7 + qG7 ≤ D + δ)
    (heff7 : (9 + 26 * (2 ^ (N - 3) : Int)) * (1 * qS7 + 3 * qG7) ≥ (10 + 24 * (2 ^ (N - 3) : Int)) * 3 * D + μ)
    (q2_9 q3_9 p2_9 : Int) (hsim9 : q2_9 + q3_9 ≤ D + δ)
    (heff9 : (9 + 26 * (2 ^ (N - 3) : Int)) * (2 * q2_9 + 3 * q3_9) ≥ (10 + 24 * (2 ^ (N - 3) : Int)) * 3 * D + μ)
    (qG_ch2 PG2 : Int) (hsim_ch2 : qG_ch2 ≤ D + δ)
    (hch_bound : 3 * qG_ch2 - PG2 + 4 * (2 ^ (N - 3) : Int) * δ ≥ 2 * (2 ^ (N - 3) : Int) * (3 * qAB4 - pA4 - pB4))
    (hdsic_A10 : 2 * (qA1 + qAB1) - pA1 + δ ≥ 2 * (qA0 + qAB0) - pA0)
    (hdsic_A41 : 3 * (qA4 + qAB4) - pA4 + δ ≥ 3 * (qA1 + qAB1) - pA1)
    (hdsic_B32 : 2 * (qB3 + qAB3) - pB3 + δ ≥ 2 * (qB2 + qAB2) - pB2)
    (hdsic_B43 : 3 * (qB4 + qAB4) - pB4 + δ ≥ 3 * (qB3 + qAB3) - pB3)
    (hdsic_S59 : 1 * qS5 - pS5 + δ ≥ 1 * q2_9 - p2_9)
    (hdsic_S79 : 1 * qS7 - pS7 + δ ≥ 1 * q2_9 - p2_9)
    (hdsic_9ch2 : 2 * (2 * q2_9 - p2_9) + δ ≥ 2 * qG_ch2 - PG2)
    (hdom : (9 + 26 * (2 ^ (N - 3) : Int)) * ((30 + 116 * (2 ^ (N - 3) : Int)) * δ) <
            (6 + 12 * (2 ^ (N - 3) : Int)) * μ) :
    False := by
  let t : Int := (2 ^ (N - 3) : Int)
  have ht_pos : t > 0 := pow2_pos (N - 3)
  let rDen : Int := 9 + 26 * t
  let rNum : Int := 10 + 24 * t
  have hrDen_pos : rDen > 0 := by omega
  have hch_bound' : 3 * qG_ch2 - PG2 + 4 * t * δ ≥ 2 * t * (3 * qAB4 - pA4 - pB4) := hch_bound
  have htop_lin :
      (1 * qS5 + 3 * qG5) + (1 * qS7 + 3 * qG7) + 4 * (2 * q2_9 + 3 * q3_9) + 2 * (3 * qG_ch2 - PG2)
      ≤ 20 * D + 30 * δ := by
    omega
  have hbot_lin :
      4 * (1 * qA0 + 3 * qB0 + 4 * qAB0 + 3 * qG0) +
      2 * (2 * qA1 + 3 * qB1 + 5 * qAB1 + 3 * qG1) +
      4 * (3 * qA2 + 1 * qB2 + 4 * qAB2 + 3 * qG2) +
      2 * (3 * qA3 + 2 * qB3 + 5 * qAB3 + 3 * qG3)
      ≤ 48 * D + 4 * (3 * qAB4 - pA4 - pB4) + 108 * δ := by
    omega
  let W_top : Int := (1 * qS5 + 3 * qG5) + (1 * qS7 + 3 * qG7) + 4 * (2 * q2_9 + 3 * q3_9)
  let W_bot : Int :=
    4 * (1 * qA0 + 3 * qB0 + 4 * qAB0 + 3 * qG0) +
    2 * (2 * qA1 + 3 * qB1 + 5 * qAB1 + 3 * qG1) +
    4 * (3 * qA2 + 1 * qB2 + 4 * qAB2 + 3 * qG2) +
    2 * (3 * qA3 + 2 * qB3 + 5 * qAB3 + 3 * qG3)
  have hbot_scaled : t * W_bot ≤ t * (48 * D + 4 * (3 * qAB4 - pA4 - pB4) + 108 * δ) :=
    Int.mul_le_mul_of_nonneg_left hbot_lin (Int.le_of_lt ht_pos)
  have hcancel : t * (48 * D + 4 * (3 * qAB4 - pA4 - pB4) + 108 * δ) ≤
      48 * t * D + 2 * (3 * qG_ch2 - PG2) + 116 * t * δ := by
    have hmul : t * (48 * D + 4 * (3 * qAB4 - pA4 - pB4) + 108 * δ) =
                48 * t * D + 2 * (2 * t * (3 * qAB4 - pA4 - pB4)) + 108 * t * δ := by
      rw [Int.mul_add, Int.mul_add]
      have h4 : (4 : Int) = 2 * 2 := rfl
      congr 1; congr 1
      · ac_rfl
      · rw [h4]; ac_rfl
      · ac_rfl
    have h8 : 2 * (4 * t * δ) = 8 * (t * δ) := by
      have : (8 : Int) = 2 * 4 := rfl; rw [this]; ac_rfl
    have h108 : 108 * t * δ = 108 * (t * δ) := by ac_rfl
    have h116 : 116 * t * δ = 116 * (t * δ) := by ac_rfl
    omega
  have hW_upper : W_top + t * W_bot ≤ (20 + 48 * t) * D + (30 + 116 * t) * δ := by
    have h1 := Int.le_trans hbot_scaled hcancel
    have hfac1 : 20 * D + 48 * t * D = (20 + 48 * t) * D := by rw [Int.add_mul]
    have hfac2 : 30 * δ + 116 * t * δ = (30 + 116 * t) * δ := by rw [Int.add_mul]
    omega
  have hW_upper_scaled : rDen * (W_top + t * W_bot) ≤ rDen * ((20 + 48 * t) * D) + rDen * ((30 + 116 * t) * δ) := by
    have h := Int.mul_le_mul_of_nonneg_left hW_upper (Int.le_of_lt hrDen_pos)
    rw [Int.mul_add rDen ((20 + 48 * t) * D)] at h; exact h
  have heff0' : rDen * (1 * qA0 + 3 * qB0 + 4 * qAB0 + 3 * qG0) ≥ rNum * 4 * D + μ := heff0
  have heff1' : rDen * (2 * qA1 + 3 * qB1 + 5 * qAB1 + 3 * qG1) ≥ rNum * 5 * D + μ := heff1
  have heff2' : rDen * (3 * qA2 + 1 * qB2 + 4 * qAB2 + 3 * qG2) ≥ rNum * 4 * D + μ := heff2
  have heff3' : rDen * (3 * qA3 + 2 * qB3 + 5 * qAB3 + 3 * qG3) ≥ rNum * 5 * D + μ := heff3
  have heff5' : rDen * (1 * qS5 + 3 * qG5) ≥ rNum * 3 * D + μ := heff5
  have heff7' : rDen * (1 * qS7 + 3 * qG7) ≥ rNum * 3 * D + μ := heff7
  have heff9' : rDen * (2 * q2_9 + 3 * q3_9) ≥ rNum * 3 * D + μ := heff9
  have heff_top : rDen * W_top ≥ rNum * 18 * D + 6 * μ := by
    have h1 : rDen * W_top =
        rDen * (1 * qS5 + 3 * qG5) + rDen * (1 * qS7 + 3 * qG7) + 4 * (rDen * (2 * q2_9 + 3 * q3_9)) := by
      dsimp only [W_top]; rw [Int.mul_add, Int.mul_add]; congr 1; ac_rfl
    have h2 : rNum * 18 * D = rNum * 3 * D + rNum * 3 * D + 4 * (rNum * 3 * D) := by
      have h18 : (18 : Int) = 3 + 3 + 4 * 3 := rfl
      rw [h18, Int.mul_add, Int.mul_add, Int.add_mul, Int.add_mul]; congr 1; ac_rfl
    rw [h1, h2]; omega
  have heff_bot : rDen * W_bot ≥ rNum * 52 * D + 12 * μ := by
    have h1 : rDen * W_bot =
        4 * (rDen * (1 * qA0 + 3 * qB0 + 4 * qAB0 + 3 * qG0)) +
        2 * (rDen * (2 * qA1 + 3 * qB1 + 5 * qAB1 + 3 * qG1)) +
        4 * (rDen * (3 * qA2 + 1 * qB2 + 4 * qAB2 + 3 * qG2)) +
        2 * (rDen * (3 * qA3 + 2 * qB3 + 5 * qAB3 + 3 * qG3)) := by
      dsimp only [W_bot]; rw [Int.mul_add, Int.mul_add, Int.mul_add]
      congr 1; congr 1; congr 1 <;> ac_rfl
      all_goals ac_rfl
    have h2 : rNum * 52 * D = 4 * (rNum * 4 * D) + 2 * (rNum * 5 * D) + 4 * (rNum * 4 * D) + 2 * (rNum * 5 * D) := by
      have h52 : (52 : Int) = 4 * 4 + 2 * 5 + 4 * 4 + 2 * 5 := rfl
      rw [h52, Int.mul_add, Int.mul_add, Int.mul_add, Int.add_mul, Int.add_mul, Int.add_mul]
      congr 1; congr 1; congr 1 <;> ac_rfl
      all_goals ac_rfl
    rw [h1, h2]; omega
  have heff_bot_t : t * (rDen * W_bot) ≥ t * (rNum * 52 * D + 12 * μ) :=
    Int.mul_le_mul_of_nonneg_left heff_bot (Int.le_of_lt ht_pos)
  have hLHS_eq : rDen * (W_top + t * W_bot) = rDen * W_top + t * (rDen * W_bot) := by
    rw [Int.mul_add]; congr 1; ac_rfl
  have hRHS_eq : rNum * 18 * D + t * (rNum * 52 * D) = rDen * ((20 + 48 * t) * D) := by
    have h1 : t * (rNum * 52 * D) = rNum * (52 * t) * D := by ac_rfl
    have h2 : rNum * 18 * D + rNum * (52 * t) * D = rNum * (18 + 52 * t) * D := by
      rw [← Int.add_mul, ← Int.mul_add]
    have h3 : (18 + 52 * t : Int) = 2 * rDen := by dsimp only [rDen]; omega
    have h4 : (20 + 48 * t : Int) = 2 * rNum := by dsimp only [rNum]; omega
    rw [h1, h2, h3, h4]; ac_rfl
  have hmu_eq : 6 * μ + t * (12 * μ) = (6 + 12 * t) * μ := by
    rw [Int.add_mul]; congr 1; ac_rfl
  rw [Int.mul_add t (rNum * 52 * D) (12 * μ)] at heff_bot_t
  have hdom' : rDen * ((30 + 116 * t) * δ) < (6 + 12 * t) * μ := hdom
  omega

theorem sumVN_eq_of_zero {f : Nat → Nat} (v : Nat)
    (h1 : v ≠ 1 → f 1 = 0) (h2 : v ≠ 2 → f 2 = 0) (h3 : v ≠ 3 → f 3 = 0)
    (hv : 1 ≤ v ∧ v ≤ 3) : sumVN f = f v := by
  unfold sumVN
  have hc : v = 1 ∨ v = 2 ∨ v = 3 := by omega
  rcases hc with rfl | rfl | rfl
  · rw [h2 (by omega), h3 (by omega)]; omega
  · rw [h1 (by omega), h3 (by omega)]; omega
  · rw [h1 (by omega), h2 (by omega)]; omega

theorem sumVN_zero {f : Nat → Nat} (h1 : f 1 = 0) (h2 : f 2 = 0) (h3 : f 3 = 0) :
    sumVN f = 0 := by
  unfold sumVN; omega

def listMax : List Nat → Nat
  | [] => 0
  | x :: xs => max x (listMax xs)

theorem le_listMax {x : Nat} {l : List Nat} (h : x ∈ l) : x ≤ listMax l := by
  induction l with
  | nil => cases h
  | cons y ys ih =>
    simp only [List.mem_cons] at h
    rcases h with rfl | hr
    · exact Nat.le_max_left ..
    · exact Nat.le_trans (ih hr) (Nat.le_max_right ..)

/--
  COMPANION THEOREM — `farkas_ub_real_R`:
  Removes the common integer denominator `D` assumption on the Farkas upper bound completely!
  For EVERY real-valued mechanism `M : RealRandMech` over arbitrary Cauchy reals `RealR := Nat → Nat`
  obeying `RealAxioms M` (with `leR` inequalities and ZERO common denominator) and EVERY `N >= 3`,
  there exists a profile `P` with `2 <= size P <= N` such that
      `leR (fun k => U_den_nat N * W_real M P k) (fun k => U_num_nat N * opt_nat P * k)`!
-/
def U_num_nat (N : Nat) : Nat := 10 + 24 * 2 ^ (N - 3)
def U_den_nat (N : Nat) : Nat := 9 + 26 * 2 ^ (N - 3)
def opt_nat (P : Prof) : Nat :=
  if topV P 1 + topV P 2 ≥ topV P 3 then topV P 1 + topV P 2 else topV P 3

theorem farkas_ub_real_R (M : RealRandMech) (hM : RealAxioms M) (N : Nat) (hN : N ≥ 3) :
    ∃ P : Prof, 2 ≤ size P ∧ size P ≤ N ∧
      leR (fun k => U_den_nat N * W_real M P k) (fun k => U_num_nat N * opt_nat P * k) := by
  let kk := N - 2
  have hkk : kk ≥ 1 := by omega
  refine Classical.byContradiction (fun hne => ?_)
  have hall : ∀ P, 2 ≤ size P → size P ≤ N →
      ¬ leR (fun k => U_den_nat N * W_real M P k) (fun k => U_num_nat N * opt_nat P * k) :=
    fun P h1 h2 hP => hne ⟨P, h1, h2, hP⟩
  have hUden_pos : U_den_nat N ≥ 1 := by unfold U_den_nat; omega
  have hev : ∀ P, 2 ≤ size P → size P ≤ N →
      ∃ e K : Nat, e ≥ 1 ∧ ∀ k ≥ K, e * (U_den_nat N * W_real M P k) > e * (U_num_nat N * opt_nat P * k) + k := by
    intro P h1 h2
    exact not_leR_regular_eventually (W_real M P) (U_den_nat N) (U_num_nat N * opt_nat P)
      (hM.regW P) hUden_pos (hall P h1 h2)
  -- Size and opt facts for the 7 welfare profiles
  have pAB_sz : ∀ a b, 1 ≤ a → a ≤ 3 → 1 ≤ b → b ≤ 3 → size (pAB a b kk) = N := by
    intro a b ha1 ha3 hb1 hb3; simp only [size, pAB, ind]
    have ha : a = 1 ∨ a = 2 ∨ a = 3 := by omega
    have hb : b = 1 ∨ b = 2 ∨ b = 3 := by omega
    rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl <;> simp <;> omega
  have pAB_optN : ∀ a b, 1 ≤ a → a ≤ 3 → 1 ≤ b → b ≤ 3 → a + b ≥ 3 → opt_nat (pAB a b kk) = a + b := by
    intro a b ha1 ha3 hb1 hb3 hab
    have h1 : topV (pAB a b kk) 1 = a := by
      have ha : a = 1 ∨ a = 2 ∨ a = 3 := by omega
      rcases ha with rfl | rfl | rfl <;> (unfold topV pAB ind; simp)
    have h2 : topV (pAB a b kk) 2 = b := by
      have hb : b = 1 ∨ b = 2 ∨ b = 3 := by omega
      rcases hb with rfl | rfl | rfl <;> (unfold topV pAB ind; simp)
    have h3 : topV (pAB a b kk) 3 = 3 := by unfold topV pAB ind; simp [show kk > 0 by omega]
    unfold opt_nat; rw [h1, h2, h3]; split <;> omega
  have pS1_sz : size (pS 1 1) = 2 := by decide
  have pS2_sz : size (pS 2 1) = 2 := by decide
  have p9_sz  : size p9 = 2 := by decide
  have pS1_opt : opt_nat (pS 1 1) = 3 := by decide
  have pS2_opt : opt_nat (pS 2 1) = 3 := by decide
  have p9_opt  : opt_nat p9 = 3 := by decide
  -- Extract strict exceedance thresholds `(e_i, K_i)` on the 7 welfare profiles
  rcases hev (pAB 1 3 kk) (by rw [pAB_sz 1 3 (by omega) (by omega) (by omega) (by omega)]; omega)
      (by rw [pAB_sz 1 3 (by omega) (by omega) (by omega) (by omega)]; omega) with ⟨e0, Ke0, he0p, hE0⟩
  rcases hev (pAB 2 3 kk) (by rw [pAB_sz 2 3 (by omega) (by omega) (by omega) (by omega)]; omega)
      (by rw [pAB_sz 2 3 (by omega) (by omega) (by omega) (by omega)]; omega) with ⟨e1, Ke1, he1p, hE1⟩
  rcases hev (pAB 3 1 kk) (by rw [pAB_sz 3 1 (by omega) (by omega) (by omega) (by omega)]; omega)
      (by rw [pAB_sz 3 1 (by omega) (by omega) (by omega) (by omega)]; omega) with ⟨e2, Ke2, he2p, hE2⟩
  rcases hev (pAB 3 2 kk) (by rw [pAB_sz 3 2 (by omega) (by omega) (by omega) (by omega)]; omega)
      (by rw [pAB_sz 3 2 (by omega) (by omega) (by omega) (by omega)]; omega) with ⟨e3, Ke3, he3p, hE3⟩
  rcases hev (pS 1 1) (by omega) (by omega) with ⟨e5, Ke5, he5p, hE5⟩
  rcases hev (pS 2 1) (by omega) (by omega) with ⟨e7, Ke7, he7p, hE7⟩
  rcases hev p9 (by omega) (by omega) with ⟨e9, Ke9, he9p, hE9⟩
  -- Choose uniform precision multiplier `E` dominating ALL slack multipliers!
  let es : List Nat := [e0, e1, e2, e3, e5, e7, e9]
  let emax := listMax es
  let tN : Nat := 2 ^ (N - 3)
  let E : Nat := emax * (9 + 26 * tN) * (30 + 116 * tN) + 1
  have hE_pos : E ≥ 1 := by omega
  -- Helper: given a finite list of `∀ j < m, ∃ K, ∀ k ≥ K, P j k`, extract one common `K_chain`!
  have hchain_K : ∀ m : Nat, (∀ j, j < m → ∃ K, ∀ k ≥ K,
      E * ((j + 2) * (2 * 3 * M.X (pCh (j + 1)) 3 3 k) + (j + 3) * M.Pay (pCh j) 3 3 k) ≤
      E * ((j + 3) * (3 * M.X (pCh j) 3 3 k) + (j + 2) * (2 * M.Pay (pCh (j + 1)) 3 3 k)) + k) →
      ∃ K : Nat, ∀ j, j < m → ∀ k ≥ K,
        E * ((j + 2) * (2 * 3 * M.X (pCh (j + 1)) 3 3 k) + (j + 3) * M.Pay (pCh j) 3 3 k) ≤
        E * ((j + 3) * (3 * M.X (pCh j) 3 3 k) + (j + 2) * (2 * M.Pay (pCh (j + 1)) 3 3 k)) + k := by
    intro m
    induction m with
    | zero => intro _; exact ⟨0, fun _ h => by omega⟩
    | succ m' ih =>
      intro hall'
      rcases ih (fun j hj => hall' j (Nat.lt_succ_of_lt hj)) with ⟨K1, hK1⟩
      rcases hall' m' (Nat.lt_succ_self m') with ⟨K2, hK2⟩
      refine ⟨max K1 K2, fun j hj k hk => ?_⟩
      by_cases hlt : j < m'
      · exact hK1 j hlt k (Nat.le_trans (Nat.le_max_left ..) hk)
      · have heq : j = m' := by omega
        subst heq; exact hK2 k (Nat.le_trans (Nat.le_max_right ..) hk)
  -- Collect finite K thresholds for every RealAxioms call at precision `E`
  have hdev_ch : ∀ j, IsDev2 (pCh j) 3 3 3 3 3 3 (pCh (j + 1)) := fun j x y => by indsimp
  have hch_all : ∃ Kch : Nat, ∀ j, j < N - 3 → ∀ k ≥ Kch,
      E * ((j + 2) * (2 * 3 * M.X (pCh (j + 1)) 3 3 k) + (j + 3) * M.Pay (pCh j) 3 3 k) ≤
      E * ((j + 3) * (3 * M.X (pCh j) 3 3 k) + (j + 2) * (2 * M.Pay (pCh (j + 1)) 3 3 k)) + k := by
    apply hchain_K (N - 3)
    intro j _
    have hpj : pCh j 3 3 = j + 2 := by unfold pCh ind; simp
    have hpj1 : pCh (j + 1) 3 3 = j + 3 := by unfold pCh ind; simp
    have hax := hM.fnpSame (pCh j) (pCh (j + 1)) 3 3 3 3 (by unfold grid; omega) (by unfold grid; omega)
      (by rw [hpj]; omega) (hdev_ch j) E
    rw [hpj, hpj1] at hax
    simpa [covvN] using hax
  rcases hch_all with ⟨Kch, hKch⟩
  -- FNP chain end: pCh (N - 3) -> pAB 3 3 kk
  have hdev_end : IsDev2 (pCh (N - 3)) 3 3 1 3 2 3 (pAB 3 3 kk) := fun x y => by indsimp
  have hpCh_end : pCh (N - 3) 3 3 = N - 1 := by unfold pCh ind; simp; omega
  have hpAB_A : pAB 3 3 kk 1 3 = 1 := by unfold pAB ind; simp
  have hpAB_B : pAB 3 3 kk 2 3 = 1 := by unfold pAB ind; simp
  rcases hM.fnpDiff (pCh (N - 3)) (pAB 3 3 kk) 3 3 1 3 2 3
      (by unfold grid; omega) (by unfold grid; omega) (by unfold grid; omega)
      (by rw [hpCh_end]; omega) (by decide) hdev_end E with ⟨Kend, hKend⟩
  -- Remaining finite RealAxioms calls at precision `E`
  rcases hM.feas (pAB 1 3 kk) E with ⟨Kf0, hKf0⟩
  rcases hM.feas (pAB 2 3 kk) E with ⟨Kf1, hKf1⟩
  rcases hM.feas (pAB 3 1 kk) E with ⟨Kf2, hKf2⟩
  rcases hM.feas (pAB 3 2 kk) E with ⟨Kf3, hKf3⟩
  rcases hM.feas (pAB 3 3 kk) E with ⟨Kf4, hKf4⟩
  rcases hM.feas (pS 1 1) E with ⟨Kf5, hKf5⟩
  rcases hM.feas (pS 2 1) E with ⟨Kf7, hKf7⟩
  rcases hM.feas p9 E with ⟨Kf9, hKf9⟩
  rcases hM.feas (pCh 0) E with ⟨Kfc, hKfc⟩
  rcases hM.yA (pAB 1 3 kk) 1 E with ⟨KyA0, hKyA0⟩
  rcases hM.yA (pAB 2 3 kk) 2 E with ⟨KyA1, hKyA1⟩
  rcases hM.yB (pAB 3 1 kk) 1 E with ⟨KyB2, hKyB2⟩
  rcases hM.yB (pAB 3 2 kk) 2 E with ⟨KyB3, hKyB3⟩
  rcases hM.ir (pAB 1 3 kk) 1 1 E with ⟨Kir0, hKir0⟩
  rcases hM.ir (pAB 3 1 kk) 2 1 E with ⟨Kir2, hKir2⟩
  rcases hM.dsic (pAB 2 3 kk) (pAB 1 3 kk) 1 2 1 1 (by unfold grid; omega) (by unfold grid; omega)
      (by unfold pAB ind; simp) (fun x y => by indsimp) E with ⟨Kd10, hKd10⟩
  rcases hM.dsic (pAB 3 3 kk) (pAB 2 3 kk) 1 3 1 2 (by unfold grid; omega) (by unfold grid; omega)
      (by unfold pAB ind; simp) (fun x y => by indsimp) E with ⟨Kd41, hKd41⟩
  rcases hM.dsic (pAB 3 2 kk) (pAB 3 1 kk) 2 2 2 1 (by unfold grid; omega) (by unfold grid; omega)
      (by unfold pAB ind; simp) (fun x y => by indsimp) E with ⟨Kd32, hKd32⟩
  rcases hM.dsic (pAB 3 3 kk) (pAB 3 2 kk) 2 3 2 2 (by unfold grid; omega) (by unfold grid; omega)
      (by unfold pAB ind; simp) (fun x y => by indsimp) E with ⟨Kd43, hKd43⟩
  rcases hM.dsic (pS 1 1) p9 1 1 3 2 (by unfold grid; omega) (by unfold grid; omega)
      (by unfold pS ind; simp) (fun x y => by indsimp) E with ⟨Kd59, hKd59⟩
  rcases hM.dsic (pS 2 1) p9 2 1 3 2 (by unfold grid; omega) (by unfold grid; omega)
      (by unfold pS ind; simp) (fun x y => by indsimp) E with ⟨Kd79, hKd79⟩
  rcases hM.dsic p9 (pCh 0) 3 2 3 3 (by unfold grid; omega) (by unfold grid; omega)
      (by unfold p9 ind; simp) (fun x y => by indsimp) E with ⟨Kd9c, hKd9c⟩
  -- Pick ONE common precision `k >= 1` above ALL finite `K` thresholds (O(1) via `listMax`!)
  let ks : List Nat := [1, Ke0, Ke1, Ke2, Ke3, Ke5, Ke7, Ke9, Kch, Kend,
    Kf0, Kf1, Kf2, Kf3, Kf4, Kf5, Kf7, Kf9, Kfc,
    KyA0, KyA1, KyB2, KyB3, Kir0, Kir2,
    Kd10, Kd41, Kd32, Kd43, Kd59, Kd79, Kd9c]
  let k := listMax ks
  have hk_pos : k ≥ 1 := le_listMax (by simp [ks])
  -- Helper to reduce `sumVN` for `pAB a b kk`
  have pAB_r : ∀ a b, 1 ≤ a → a ≤ 3 → 1 ≤ b → b ≤ 3 →
      sumVN (fun v => M.X (pAB a b kk) 1 v k) = M.X (pAB a b kk) 1 a k ∧
      sumVN (fun v => M.X (pAB a b kk) 2 v k) = M.X (pAB a b kk) 2 b k ∧
      sumVN (fun v => M.X (pAB a b kk) 3 v k) = M.X (pAB a b kk) 3 3 k ∧
      sumVN (fun x => sumVN (fun y => M.Y (pAB a b kk) x y k)) = M.Y (pAB a b kk) a b k ∧
      sumVN (fun y => M.Y (pAB a b kk) a y k) = M.Y (pAB a b kk) a b k ∧
      sumVN (fun x => M.Y (pAB a b kk) x b k) = M.Y (pAB a b kk) a b k ∧
      W_real M (pAB a b kk) k = a * M.X (pAB a b kk) 1 a k + b * M.X (pAB a b kk) 2 b k + 3 * M.X (pAB a b kk) 3 3 k := by
    intro a b ha1 ha3 hb1 hb3
    have hP1 : ∀ v, v ≠ a → pAB a b kk 1 v = 0 := by intro v hv; simp only [pAB, ind]; split <;> split <;> split <;> omega
    have hP2 : ∀ v, v ≠ b → pAB a b kk 2 v = 0 := by intro v hv; simp only [pAB, ind]; split <;> split <;> split <;> omega
    have hP3 : ∀ v, v ≠ 3 → pAB a b kk 3 v = 0 := by intro v hv; simp only [pAB, ind]; split <;> split <;> split <;> omega
    have zx : ∀ m v, pAB a b kk m v = 0 → M.X (pAB a b kk) m v k = 0 := fun m v h => (hM.supp _ m v h k).1
    have zy : ∀ x y, pAB a b kk 1 x = 0 ∨ pAB a b kk 2 y = 0 → M.Y (pAB a b kk) x y k = 0 := fun x y h => hM.ysupp _ x y h k
    have sX1 := sumVN_eq_of_zero (f := fun v => M.X (pAB a b kk) 1 v k) a (fun h => zx 1 1 (hP1 1 (Ne.symm h))) (fun h => zx 1 2 (hP1 2 (Ne.symm h))) (fun h => zx 1 3 (hP1 3 (Ne.symm h))) ⟨ha1, ha3⟩
    have sX2 := sumVN_eq_of_zero (f := fun v => M.X (pAB a b kk) 2 v k) b (fun h => zx 2 1 (hP2 1 (Ne.symm h))) (fun h => zx 2 2 (hP2 2 (Ne.symm h))) (fun h => zx 2 3 (hP2 3 (Ne.symm h))) ⟨hb1, hb3⟩
    have sX3 := sumVN_eq_of_zero (f := fun v => M.X (pAB a b kk) 3 v k) 3 (fun h => zx 3 1 (hP3 1 (by omega))) (fun h => zx 3 2 (hP3 2 (by omega))) (fun h => zx 3 3 (hP3 3 (by omega))) ⟨by omega, by omega⟩
    have sYa := sumVN_eq_of_zero (f := fun y => M.Y (pAB a b kk) a y k) b (fun h => zy a 1 (Or.inr (hP2 1 (Ne.symm h)))) (fun h => zy a 2 (Or.inr (hP2 2 (Ne.symm h)))) (fun h => zy a 3 (Or.inr (hP2 3 (Ne.symm h)))) ⟨hb1, hb3⟩
    have sYb := sumVN_eq_of_zero (f := fun x => M.Y (pAB a b kk) x b k) a (fun h => zy 1 b (Or.inl (hP1 1 (Ne.symm h)))) (fun h => zy 2 b (Or.inl (hP1 2 (Ne.symm h)))) (fun h => zy 3 b (Or.inl (hP1 3 (Ne.symm h)))) ⟨ha1, ha3⟩
    have sY : sumVN (fun x => sumVN (fun y => M.Y (pAB a b kk) x y k)) = M.Y (pAB a b kk) a b k := by
      have hr : ∀ x, x ≠ a → sumVN (fun y => M.Y (pAB a b kk) x y k) = 0 := fun x hx =>
        sumVN_zero (f := fun y => M.Y (pAB a b kk) x y k) (zy x 1 (Or.inl (hP1 x hx))) (zy x 2 (Or.inl (hP1 x hx))) (zy x 3 (Or.inl (hP1 x hx)))
      rw [sumVN_eq_of_zero (f := fun x => sumVN (fun y => M.Y (pAB a b kk) x y k)) a (fun h => hr 1 (Ne.symm h)) (fun h => hr 2 (Ne.symm h)) (fun h => hr 3 (Ne.symm h)) ⟨ha1, ha3⟩, sYa]
    have sW1 := sumVN_eq_of_zero (f := fun v => v * M.X (pAB a b kk) 1 v k) a (fun h => by rw [zx 1 1 (hP1 1 (Ne.symm h))]) (fun h => by rw [zx 1 2 (hP1 2 (Ne.symm h))]) (fun h => by rw [zx 1 3 (hP1 3 (Ne.symm h))]) ⟨ha1, ha3⟩
    have sW2 := sumVN_eq_of_zero (f := fun v => v * M.X (pAB a b kk) 2 v k) b (fun h => by rw [zx 2 1 (hP2 1 (Ne.symm h))]) (fun h => by rw [zx 2 2 (hP2 2 (Ne.symm h))]) (fun h => by rw [zx 2 3 (hP2 3 (Ne.symm h))]) ⟨hb1, hb3⟩
    have sW3 := sumVN_eq_of_zero (f := fun v => v * M.X (pAB a b kk) 3 v k) 3 (fun h => by rw [zx 3 1 (hP3 1 (by omega))]) (fun h => by rw [zx 3 2 (hP3 2 (by omega))]) (fun h => by rw [zx 3 3 (hP3 3 (by omega))]) ⟨by omega, by omega⟩
    exact ⟨sX1, sX2, sX3, sY, sYa, sYb, by unfold W_real; rw [sW1, sW2, sW3]⟩
  have r0 := pAB_r 1 3 (by omega) (by omega) (by omega) (by omega)
  have r1 := pAB_r 2 3 (by omega) (by omega) (by omega) (by omega)
  have r2 := pAB_r 3 1 (by omega) (by omega) (by omega) (by omega)
  have r3 := pAB_r 3 2 (by omega) (by omega) (by omega) (by omega)
  have r4 := pAB_r 3 3 (by omega) (by omega) (by omega) (by omega)
  -- Scaled Int variables at precision `k`, scaled by `E` (so `D := E * k`, `δ := k`)!
  let D : Int := (E : Int) * (k : Int)
  let δ : Int := (k : Int)
  let sc (n : Nat) : Int := (E : Int) * (n : Int)
  let qAB0 := sc (M.Y (pAB 1 3 kk) 1 3 k); let qA0 := sc (M.X (pAB 1 3 kk) 1 1 k) - qAB0
  let qB0 := sc (M.X (pAB 1 3 kk) 2 3 k) - qAB0; let qG0 := sc (M.X (pAB 1 3 kk) 3 3 k); let pA0 := sc (M.Pay (pAB 1 3 kk) 1 1 k)
  let qAB1 := sc (M.Y (pAB 2 3 kk) 2 3 k); let qA1 := sc (M.X (pAB 2 3 kk) 1 2 k) - qAB1
  let qB1 := sc (M.X (pAB 2 3 kk) 2 3 k) - qAB1; let qG1 := sc (M.X (pAB 2 3 kk) 3 3 k); let pA1 := sc (M.Pay (pAB 2 3 kk) 1 2 k)
  let qAB2 := sc (M.Y (pAB 3 1 kk) 3 1 k); let qA2 := sc (M.X (pAB 3 1 kk) 1 3 k) - qAB2
  let qB2 := sc (M.X (pAB 3 1 kk) 2 1 k) - qAB2; let qG2 := sc (M.X (pAB 3 1 kk) 3 3 k); let pB2 := sc (M.Pay (pAB 3 1 kk) 2 1 k)
  let qAB3 := sc (M.Y (pAB 3 2 kk) 3 2 k); let qA3 := sc (M.X (pAB 3 2 kk) 1 3 k) - qAB3
  let qB3 := sc (M.X (pAB 3 2 kk) 2 2 k) - qAB3; let qG3 := sc (M.X (pAB 3 2 kk) 3 3 k); let pB3 := sc (M.Pay (pAB 3 2 kk) 2 2 k)
  let qAB4 := sc (M.Y (pAB 3 3 kk) 3 3 k); let qA4 := sc (M.X (pAB 3 3 kk) 1 3 k) - qAB4
  let qB4 := sc (M.X (pAB 3 3 kk) 2 3 k) - qAB4; let qG4 := sc (M.X (pAB 3 3 kk) 3 3 k)
  let pA4 := sc (M.Pay (pAB 3 3 kk) 1 3 k); let pB4 := sc (M.Pay (pAB 3 3 kk) 2 3 k)
  let qS5 := sc (M.X (pS 1 1) 1 1 k); let qG5 := sc (M.X (pS 1 1) 3 3 k); let pS5 := sc (M.Pay (pS 1 1) 1 1 k)
  let qS7 := sc (M.X (pS 2 1) 2 1 k); let qG7 := sc (M.X (pS 2 1) 3 3 k); let pS7 := sc (M.Pay (pS 2 1) 2 1 k)
  let q2_9 := sc (M.X p9 3 2 k); let q3_9 := sc (M.X p9 3 3 k); let p2_9 := sc (M.Pay p9 3 2 k)
  let qG_ch2 := sc (M.X (pCh 0) 3 3 k); let PG2 := sc (M.Pay (pCh 0) 3 3 k)
  -- Helper: convert strict `e_i` exceedance on `W_real M P k` to uniform `μ := (E / emax) * k`!
  -- Wait: multiply `e_i * (U_den * W) > e_i * (U_num * opt * k) + k` by `E / e_i`? Better:
  -- Multiply by `E`: `e_i * (U_den * (E * W)) > e_i * (U_num * opt * D) + E * k` -> wait,
  -- even cleaner: keep `μ_base := (9 + 26 * tN) * (30 + 104 * tN) * k + 1`!
  -- Since `E = emax * (9 + 26 * tN) * (30 + 104 * tN) + 1` and `e_i <= emax`,
  -- `E * (U_den * W) - E * (U_num * opt * k) >= (E / emax) * k`!
  -- Specifically: `e_i * (U_den * (E * W) - U_num * opt * D) >= E * k >= e_i * ((9 + 26 * tN) * (30 + 104 * tN) * k) + k`
  -- hence `U_den * (E * W) - U_num * opt * D >= (9 + 26 * tN) * (30 + 104 * tN) * k + 1`!!
  let μ : Int := ((9 + 26 * (2 ^ (N - 3) : Int)) * (30 + 116 * (2 ^ (N - 3) : Int))) * (k : Int) + 1
  have hcast_t : ((tN : Nat) : Int) = (2 ^ (N - 3) : Int) := by dsimp only [tN]; simp
  have hcast_den : ((U_den_nat N : Nat) : Int) = 9 + 26 * (2 ^ (N - 3) : Int) := by unfold U_den_nat; simp
  have hcast_num : ((U_num_nat N : Nat) : Int) = 10 + 24 * (2 ^ (N - 3) : Int) := by unfold U_num_nat; simp
  have hlift_eff : ∀ (P : Prof) (e_i optV : Nat), e_i ≥ 1 → e_i ≤ emax → opt_nat P = optV →
      e_i * (U_den_nat N * W_real M P k) > e_i * (U_num_nat N * opt_nat P * k) + k →
      (9 + 26 * (2 ^ (N - 3) : Int)) * sc (W_real M P k) ≥
        (10 + 24 * (2 ^ (N - 3) : Int)) * (optV : Int) * D + μ := by
    intro P e_i optV hep hele hopt hgt
    rw [hopt] at hgt
    have hmulE : E * (e_i * (U_den_nat N * W_real M P k)) ≥ E * (e_i * (U_num_nat N * optV * k) + k) :=
      Nat.mul_le_mul_left E (Nat.le_of_lt hgt)
    have hEge : E ≥ e_i * ((9 + 26 * tN) * (30 + 116 * tN)) + 1 := by
      have hm : e_i * ((9 + 26 * tN) * (30 + 116 * tN)) ≤ emax * ((9 + 26 * tN) * (30 + 116 * tN)) :=
        Nat.mul_le_mul_right _ hele
      dsimp only [E]; rw [Nat.mul_assoc emax]; omega
    have hEk : E * k ≥ e_i * ((9 + 26 * tN) * (30 + 116 * tN) * k) + k := by
      have hm := Nat.mul_le_mul_right k hEge
      rw [Nat.add_mul, Nat.one_mul, Nat.mul_assoc] at hm; exact hm
    have hstep1 : e_i * (U_den_nat N * (E * W_real M P k)) ≥
        e_i * (U_num_nat N * optV * (E * k) + (9 + 26 * tN) * (30 + 116 * tN) * k) + k := by
      have eL : E * (e_i * (U_den_nat N * W_real M P k)) = e_i * (U_den_nat N * (E * W_real M P k)) := by ac_rfl
      have eR : E * (e_i * (U_num_nat N * optV * k) + k) = e_i * (U_num_nat N * optV * (E * k)) + E * k := by
        rw [Nat.mul_add]; congr 1; ac_rfl
      rw [eL, eR] at hmulE
      rw [Nat.mul_add]; omega
    have hstrict : e_i * (U_den_nat N * (E * W_real M P k)) >
        e_i * (U_num_nat N * optV * (E * k) + (9 + 26 * tN) * (30 + 116 * tN) * k) := by omega
    have hnat : U_den_nat N * (E * W_real M P k) ≥
        U_num_nat N * optV * (E * k) + (9 + 26 * tN) * (30 + 116 * tN) * k + 1 := by
      have := Nat.lt_of_mul_lt_mul_left hstrict; omega
    have hint : ((U_den_nat N * (E * W_real M P k) : Nat) : Int) ≥
        ((U_num_nat N * optV * (E * k) + ((9 + 26 * tN) * (30 + 116 * tN)) * k + 1 : Nat) : Int) := by omega
    simp only [Int.natCast_add, Int.natCast_mul] at hint
    rw [hcast_den, hcast_num, hcast_t] at hint
    dsimp only [sc, D, μ]
    exact hint
  -- Instantiate `hE0..hE9` at `k`
  have heff0 : (9 + 26 * (2 ^ (N - 3) : Int)) * (1 * qA0 + 3 * qB0 + 4 * qAB0 + 3 * qG0) ≥
      (10 + 24 * (2 ^ (N - 3) : Int)) * 4 * D + μ := by
    have h := hlift_eff (pAB 1 3 kk) e0 4 he0p (le_listMax (by simp [es])) (pAB_optN 1 3 (by omega) (by omega) (by omega) (by omega) (by omega))
      (hE0 k (le_listMax (by simp [ks])))
    have hw : sc (W_real M (pAB 1 3 kk) k) = 1 * qA0 + 3 * qB0 + 4 * qAB0 + 3 * qG0 := by
      rw [r0.2.2.2.2.2.2, Nat.one_mul]; dsimp only [sc, qA0, qB0, qAB0, qG0]
      simp only [Int.natCast_add, Int.natCast_mul, Int.mul_add]
      have h3 : ((3 : Nat) : Int) = 3 := rfl; rw [h3]
      have c2 : (E : Int) * (3 * (M.X (pAB 1 3 kk) 2 3 k : Int)) = 3 * ((E : Int) * (M.X (pAB 1 3 kk) 2 3 k : Int)) := by ac_rfl
      have c3 : (E : Int) * (3 * (M.X (pAB 1 3 kk) 3 3 k : Int)) = 3 * ((E : Int) * (M.X (pAB 1 3 kk) 3 3 k : Int)) := by ac_rfl
      omega
    rw [← hw]; exact h
  have heff1 : (9 + 26 * (2 ^ (N - 3) : Int)) * (2 * qA1 + 3 * qB1 + 5 * qAB1 + 3 * qG1) ≥
      (10 + 24 * (2 ^ (N - 3) : Int)) * 5 * D + μ := by
    have h := hlift_eff (pAB 2 3 kk) e1 5 he1p (le_listMax (by simp [es])) (pAB_optN 2 3 (by omega) (by omega) (by omega) (by omega) (by omega))
      (hE1 k (le_listMax (by simp [ks])))
    have hw : sc (W_real M (pAB 2 3 kk) k) = 2 * qA1 + 3 * qB1 + 5 * qAB1 + 3 * qG1 := by
      rw [r1.2.2.2.2.2.2]; dsimp only [sc, qA1, qB1, qAB1, qG1]
      simp only [Int.natCast_add, Int.natCast_mul, Int.mul_add]
      have h2 : ((2 : Nat) : Int) = 2 := rfl; have h3 : ((3 : Nat) : Int) = 3 := rfl; rw [h2, h3]
      have c1 : (E : Int) * (2 * (M.X (pAB 2 3 kk) 1 2 k : Int)) = 2 * ((E : Int) * (M.X (pAB 2 3 kk) 1 2 k : Int)) := by ac_rfl
      have c2 : (E : Int) * (3 * (M.X (pAB 2 3 kk) 2 3 k : Int)) = 3 * ((E : Int) * (M.X (pAB 2 3 kk) 2 3 k : Int)) := by ac_rfl
      have c3 : (E : Int) * (3 * (M.X (pAB 2 3 kk) 3 3 k : Int)) = 3 * ((E : Int) * (M.X (pAB 2 3 kk) 3 3 k : Int)) := by ac_rfl
      omega
    rw [← hw]; exact h
  have heff2 : (9 + 26 * (2 ^ (N - 3) : Int)) * (3 * qA2 + 1 * qB2 + 4 * qAB2 + 3 * qG2) ≥
      (10 + 24 * (2 ^ (N - 3) : Int)) * 4 * D + μ := by
    have h := hlift_eff (pAB 3 1 kk) e2 4 he2p (le_listMax (by simp [es])) (pAB_optN 3 1 (by omega) (by omega) (by omega) (by omega) (by omega))
      (hE2 k (le_listMax (by simp [ks])))
    have hw : sc (W_real M (pAB 3 1 kk) k) = 3 * qA2 + 1 * qB2 + 4 * qAB2 + 3 * qG2 := by
      rw [r2.2.2.2.2.2.2, Nat.one_mul]; dsimp only [sc, qA2, qB2, qAB2, qG2]
      simp only [Int.natCast_add, Int.natCast_mul, Int.mul_add]
      have h3 : ((3 : Nat) : Int) = 3 := rfl; rw [h3]
      have c1 : (E : Int) * (3 * (M.X (pAB 3 1 kk) 1 3 k : Int)) = 3 * ((E : Int) * (M.X (pAB 3 1 kk) 1 3 k : Int)) := by ac_rfl
      have c3 : (E : Int) * (3 * (M.X (pAB 3 1 kk) 3 3 k : Int)) = 3 * ((E : Int) * (M.X (pAB 3 1 kk) 3 3 k : Int)) := by ac_rfl
      omega
    rw [← hw]; exact h
  have heff3 : (9 + 26 * (2 ^ (N - 3) : Int)) * (3 * qA3 + 2 * qB3 + 5 * qAB3 + 3 * qG3) ≥
      (10 + 24 * (2 ^ (N - 3) : Int)) * 5 * D + μ := by
    have h := hlift_eff (pAB 3 2 kk) e3 5 he3p (le_listMax (by simp [es])) (pAB_optN 3 2 (by omega) (by omega) (by omega) (by omega) (by omega))
      (hE3 k (le_listMax (by simp [ks])))
    have hw : sc (W_real M (pAB 3 2 kk) k) = 3 * qA3 + 2 * qB3 + 5 * qAB3 + 3 * qG3 := by
      rw [r3.2.2.2.2.2.2]; dsimp only [sc, qA3, qB3, qAB3, qG3]
      simp only [Int.natCast_add, Int.natCast_mul, Int.mul_add]
      have h2 : ((2 : Nat) : Int) = 2 := rfl; have h3 : ((3 : Nat) : Int) = 3 := rfl; rw [h2, h3]
      have c1 : (E : Int) * (3 * (M.X (pAB 3 2 kk) 1 3 k : Int)) = 3 * ((E : Int) * (M.X (pAB 3 2 kk) 1 3 k : Int)) := by ac_rfl
      have c2 : (E : Int) * (2 * (M.X (pAB 3 2 kk) 2 2 k : Int)) = 2 * ((E : Int) * (M.X (pAB 3 2 kk) 2 2 k : Int)) := by ac_rfl
      have c3 : (E : Int) * (3 * (M.X (pAB 3 2 kk) 3 3 k : Int)) = 3 * ((E : Int) * (M.X (pAB 3 2 kk) 3 3 k : Int)) := by ac_rfl
      omega
    rw [← hw]; exact h
  -- Reduce `pS 1 1`, `pS 2 1`, `p9`, `pCh 0` sums
  have hzS5 : ∀ m v, pS 1 1 m v = 0 → M.X (pS 1 1) m v k = 0 := fun m v h => (hM.supp _ m v h k).1
  have hzS7 : ∀ m v, pS 2 1 m v = 0 → M.X (pS 2 1) m v k = 0 := fun m v h => (hM.supp _ m v h k).1
  have hz9  : ∀ m v, p9 m v = 0 → M.X p9 m v k = 0 := fun m v h => (hM.supp _ m v h k).1
  have hzc  : ∀ m v, pCh 0 m v = 0 → M.X (pCh 0) m v k = 0 := fun m v h => (hM.supp _ m v h k).1
  have hzyS5 : ∀ a b, M.Y (pS 1 1) a b k = 0 := fun a b => hM.ysupp _ a b (Or.inr (by unfold pS ind; simp)) k
  have hzyS7 : ∀ a b, M.Y (pS 2 1) a b k = 0 := fun a b => hM.ysupp _ a b (Or.inl (by unfold pS ind; simp)) k
  have hzy9  : ∀ a b, M.Y p9 a b k = 0 := fun a b => hM.ysupp _ a b (Or.inl (by unfold p9 ind; simp)) k
  have hzyc  : ∀ a b, M.Y (pCh 0) a b k = 0 := fun a b => hM.ysupp _ a b (Or.inl (by unfold pCh ind; simp)) k
  have hW5_eq : W_real M (pS 1 1) k = M.X (pS 1 1) 1 1 k + 3 * M.X (pS 1 1) 3 3 k := by
    unfold W_real sumVN; dsimp only
    rw [hzS5 1 2 (by decide), hzS5 1 3 (by decide), hzS5 2 1 (by decide), hzS5 2 2 (by decide), hzS5 2 3 (by decide),
        hzS5 3 1 (by decide), hzS5 3 2 (by decide)]; omega
  have hW7_eq : W_real M (pS 2 1) k = M.X (pS 2 1) 2 1 k + 3 * M.X (pS 2 1) 3 3 k := by
    unfold W_real sumVN; dsimp only
    rw [hzS7 1 1 (by decide), hzS7 1 2 (by decide), hzS7 1 3 (by decide), hzS7 2 2 (by decide), hzS7 2 3 (by decide),
        hzS7 3 1 (by decide), hzS7 3 2 (by decide)]; omega
  have hW9_eq : W_real M p9 k = 2 * M.X p9 3 2 k + 3 * M.X p9 3 3 k := by
    unfold W_real sumVN; dsimp only
    rw [hz9 1 1 (by decide), hz9 1 2 (by decide), hz9 1 3 (by decide), hz9 2 1 (by decide), hz9 2 2 (by decide),
        hz9 2 3 (by decide), hz9 3 1 (by decide)]; omega
  have heff5 : (9 + 26 * (2 ^ (N - 3) : Int)) * (1 * qS5 + 3 * qG5) ≥ (10 + 24 * (2 ^ (N - 3) : Int)) * 3 * D + μ := by
    have h := hlift_eff (pS 1 1) e5 3 he5p (le_listMax (by simp [es])) pS1_opt (hE5 k (le_listMax (by simp [ks])))
    have hw : sc (W_real M (pS 1 1) k) = 1 * qS5 + 3 * qG5 := by
      rw [hW5_eq]; dsimp only [sc, qS5, qG5]; simp only [Int.natCast_add, Int.natCast_mul, Int.mul_add]
      have h3 : ((3 : Nat) : Int) = 3 := rfl; rw [h3]
      have c2 : (E : Int) * (3 * (M.X (pS 1 1) 3 3 k : Int)) = 3 * ((E : Int) * (M.X (pS 1 1) 3 3 k : Int)) := by ac_rfl
      omega
    rw [← hw]; exact h
  have heff7 : (9 + 26 * (2 ^ (N - 3) : Int)) * (1 * qS7 + 3 * qG7) ≥ (10 + 24 * (2 ^ (N - 3) : Int)) * 3 * D + μ := by
    have h := hlift_eff (pS 2 1) e7 3 he7p (le_listMax (by simp [es])) pS2_opt (hE7 k (le_listMax (by simp [ks])))
    have hw : sc (W_real M (pS 2 1) k) = 1 * qS7 + 3 * qG7 := by
      rw [hW7_eq]; dsimp only [sc, qS7, qG7]; simp only [Int.natCast_add, Int.natCast_mul, Int.mul_add]
      have h3 : ((3 : Nat) : Int) = 3 := rfl; rw [h3]
      have c2 : (E : Int) * (3 * (M.X (pS 2 1) 3 3 k : Int)) = 3 * ((E : Int) * (M.X (pS 2 1) 3 3 k : Int)) := by ac_rfl
      omega
    rw [← hw]; exact h
  have heff9 : (9 + 26 * (2 ^ (N - 3) : Int)) * (2 * q2_9 + 3 * q3_9) ≥ (10 + 24 * (2 ^ (N - 3) : Int)) * 3 * D + μ := by
    have h := hlift_eff p9 e9 3 he9p (le_listMax (by simp [es])) p9_opt (hE9 k (le_listMax (by simp [ks])))
    have hw : sc (W_real M p9 k) = 2 * q2_9 + 3 * q3_9 := by
      rw [hW9_eq]; dsimp only [sc, q2_9, q3_9]; simp only [Int.natCast_add, Int.natCast_mul, Int.mul_add]
      have h2 : ((2 : Nat) : Int) = 2 := rfl; have h3 : ((3 : Nat) : Int) = 3 := rfl; rw [h2, h3]
      have c1 : (E : Int) * (2 * (M.X p9 3 2 k : Int)) = 2 * ((E : Int) * (M.X p9 3 2 k : Int)) := by ac_rfl
      have c2 : (E : Int) * (3 * (M.X p9 3 3 k : Int)) = 3 * ((E : Int) * (M.X p9 3 3 k : Int)) := by ac_rfl
      omega
    rw [← hw]; exact h
  -- Instantiate feasibility, yA/yB, IR, DSIC, and chain inequalities at `k`!
  have hsim0 : qA0 + qB0 + qAB0 + qG0 ≤ D + δ := by
    have h := hKf0 k (le_listMax (by simp [ks])); dsimp only at h; rw [r0.1, r0.2.1, r0.2.2.1, r0.2.2.2.1] at h
    have hi : ((E * (M.X (pAB 1 3 kk) 1 1 k + M.X (pAB 1 3 kk) 2 3 k + M.X (pAB 1 3 kk) 3 3 k) : Nat) : Int) ≤
              ((E * (k + M.Y (pAB 1 3 kk) 1 3 k) + k : Nat) : Int) := by omega
    dsimp only [qA0, qB0, qAB0, qG0, sc, D, δ]; simp only [Int.natCast_add, Int.natCast_mul, Int.mul_add] at hi; omega
  have hsim1 : qA1 + qB1 + qAB1 + qG1 ≤ D + δ := by
    have h := hKf1 k (le_listMax (by simp [ks])); dsimp only at h; rw [r1.1, r1.2.1, r1.2.2.1, r1.2.2.2.1] at h
    have hi : ((E * (M.X (pAB 2 3 kk) 1 2 k + M.X (pAB 2 3 kk) 2 3 k + M.X (pAB 2 3 kk) 3 3 k) : Nat) : Int) ≤
              ((E * (k + M.Y (pAB 2 3 kk) 2 3 k) + k : Nat) : Int) := by omega
    dsimp only [qA1, qB1, qAB1, qG1, sc, D, δ]; simp only [Int.natCast_add, Int.natCast_mul, Int.mul_add] at hi; omega
  have hsim2 : qA2 + qB2 + qAB2 + qG2 ≤ D + δ := by
    have h := hKf2 k (le_listMax (by simp [ks])); dsimp only at h; rw [r2.1, r2.2.1, r2.2.2.1, r2.2.2.2.1] at h
    have hi : ((E * (M.X (pAB 3 1 kk) 1 3 k + M.X (pAB 3 1 kk) 2 1 k + M.X (pAB 3 1 kk) 3 3 k) : Nat) : Int) ≤
              ((E * (k + M.Y (pAB 3 1 kk) 3 1 k) + k : Nat) : Int) := by omega
    dsimp only [qA2, qB2, qAB2, qG2, sc, D, δ]; simp only [Int.natCast_add, Int.natCast_mul, Int.mul_add] at hi; omega
  have hsim3 : qA3 + qB3 + qAB3 + qG3 ≤ D + δ := by
    have h := hKf3 k (le_listMax (by simp [ks])); dsimp only at h; rw [r3.1, r3.2.1, r3.2.2.1, r3.2.2.2.1] at h
    have hi : ((E * (M.X (pAB 3 2 kk) 1 3 k + M.X (pAB 3 2 kk) 2 2 k + M.X (pAB 3 2 kk) 3 3 k) : Nat) : Int) ≤
              ((E * (k + M.Y (pAB 3 2 kk) 3 2 k) + k : Nat) : Int) := by omega
    dsimp only [qA3, qB3, qAB3, qG3, sc, D, δ]; simp only [Int.natCast_add, Int.natCast_mul, Int.mul_add] at hi; omega
  have hsim4 : qA4 + qB4 + qAB4 + qG4 ≤ D + δ := by
    have h := hKf4 k (le_listMax (by simp [ks])); dsimp only at h; rw [r4.1, r4.2.1, r4.2.2.1, r4.2.2.2.1] at h
    have hi : ((E * (M.X (pAB 3 3 kk) 1 3 k + M.X (pAB 3 3 kk) 2 3 k + M.X (pAB 3 3 kk) 3 3 k) : Nat) : Int) ≤
              ((E * (k + M.Y (pAB 3 3 kk) 3 3 k) + k : Nat) : Int) := by omega
    dsimp only [qA4, qB4, qAB4, qG4, sc, D, δ]; simp only [Int.natCast_add, Int.natCast_mul, Int.mul_add] at hi; omega
  have hsim5 : qS5 + qG5 ≤ D + δ := by
    have h := hKf5 k (le_listMax (by simp [ks]))
    unfold sumVN at h; dsimp only at h
    rw [hzS5 1 2 (by decide), hzS5 1 3 (by decide), hzS5 2 1 (by decide), hzS5 2 2 (by decide), hzS5 2 3 (by decide),
        hzS5 3 1 (by decide), hzS5 3 2 (by decide),
        hzyS5 1 1, hzyS5 1 2, hzyS5 1 3, hzyS5 2 1, hzyS5 2 2, hzyS5 2 3, hzyS5 3 1, hzyS5 3 2, hzyS5 3 3] at h
    simp only [Nat.add_zero, Nat.zero_add] at h
    have hi : ((E * (M.X (pS 1 1) 1 1 k + M.X (pS 1 1) 3 3 k) : Nat) : Int) ≤ ((E * k + k : Nat) : Int) := by omega
    dsimp only [qS5, qG5, sc, D, δ]; simp only [Int.natCast_add, Int.natCast_mul, Int.mul_add] at hi; omega
  have hsim7 : qS7 + qG7 ≤ D + δ := by
    have h := hKf7 k (le_listMax (by simp [ks]))
    unfold sumVN at h; dsimp only at h
    rw [hzS7 1 1 (by decide), hzS7 1 2 (by decide), hzS7 1 3 (by decide), hzS7 2 2 (by decide), hzS7 2 3 (by decide),
        hzS7 3 1 (by decide), hzS7 3 2 (by decide),
        hzyS7 1 1, hzyS7 1 2, hzyS7 1 3, hzyS7 2 1, hzyS7 2 2, hzyS7 2 3, hzyS7 3 1, hzyS7 3 2, hzyS7 3 3] at h
    simp only [Nat.add_zero, Nat.zero_add] at h
    have hi : ((E * (M.X (pS 2 1) 2 1 k + M.X (pS 2 1) 3 3 k) : Nat) : Int) ≤ ((E * k + k : Nat) : Int) := by omega
    dsimp only [qS7, qG7, sc, D, δ]; simp only [Int.natCast_add, Int.natCast_mul, Int.mul_add] at hi; omega
  have hsim9 : q2_9 + q3_9 ≤ D + δ := by
    have h := hKf9 k (le_listMax (by simp [ks]))
    unfold sumVN at h; dsimp only at h
    rw [hz9 1 1 (by decide), hz9 1 2 (by decide), hz9 1 3 (by decide), hz9 2 1 (by decide), hz9 2 2 (by decide),
        hz9 2 3 (by decide), hz9 3 1 (by decide),
        hzy9 1 1, hzy9 1 2, hzy9 1 3, hzy9 2 1, hzy9 2 2, hzy9 2 3, hzy9 3 1, hzy9 3 2, hzy9 3 3] at h
    simp only [Nat.add_zero, Nat.zero_add] at h
    have hi : ((E * (M.X p9 3 2 k + M.X p9 3 3 k) : Nat) : Int) ≤ ((E * k + k : Nat) : Int) := by omega
    dsimp only [q2_9, q3_9, sc, D, δ]; simp only [Int.natCast_add, Int.natCast_mul, Int.mul_add] at hi; omega
  have hsim_ch2 : qG_ch2 ≤ D + δ := by
    have h := hKfc k (le_listMax (by simp [ks]))
    unfold sumVN at h; dsimp only at h
    rw [hzc 1 1 (by decide), hzc 1 2 (by decide), hzc 1 3 (by decide), hzc 2 1 (by decide), hzc 2 2 (by decide),
        hzc 2 3 (by decide), hzc 3 1 (by decide), hzc 3 2 (by decide),
        hzyc 1 1, hzyc 1 2, hzyc 1 3, hzyc 2 1, hzyc 2 2, hzyc 2 3, hzyc 3 1, hzyc 3 2, hzyc 3 3] at h
    simp only [Nat.add_zero, Nat.zero_add] at h
    have hi : ((E * M.X (pCh 0) 3 3 k : Nat) : Int) ≤ ((E * k + k : Nat) : Int) := by omega
    dsimp only [qG_ch2, sc, D, δ]; simp only [Int.natCast_add, Int.natCast_mul] at hi; omega
  have hqA0 : qA0 + δ ≥ 0 := by
    have h := hKyA0 k (le_listMax (by simp [ks])); dsimp only at h; rw [r0.2.2.2.2.1] at h
    have hi : ((E * M.Y (pAB 1 3 kk) 1 3 k : Nat) : Int) ≤ ((E * M.X (pAB 1 3 kk) 1 1 k + k : Nat) : Int) := by omega
    dsimp only [qA0, qAB0, sc, δ]; simp only [Int.natCast_add, Int.natCast_mul] at hi; omega
  have hqA1 : qA1 + δ ≥ 0 := by
    have h := hKyA1 k (le_listMax (by simp [ks])); dsimp only at h; rw [r1.2.2.2.2.1] at h
    have hi : ((E * M.Y (pAB 2 3 kk) 2 3 k : Nat) : Int) ≤ ((E * M.X (pAB 2 3 kk) 1 2 k + k : Nat) : Int) := by omega
    dsimp only [qA1, qAB1, sc, δ]; simp only [Int.natCast_add, Int.natCast_mul] at hi; omega
  have hqB2 : qB2 + δ ≥ 0 := by
    have h := hKyB2 k (le_listMax (by simp [ks])); dsimp only at h; rw [r2.2.2.2.2.2.1] at h
    have hi : ((E * M.Y (pAB 3 1 kk) 3 1 k : Nat) : Int) ≤ ((E * M.X (pAB 3 1 kk) 2 1 k + k : Nat) : Int) := by omega
    dsimp only [qB2, qAB2, sc, δ]; simp only [Int.natCast_add, Int.natCast_mul] at hi; omega
  have hqB3 : qB3 + δ ≥ 0 := by
    have h := hKyB3 k (le_listMax (by simp [ks])); dsimp only at h; rw [r3.2.2.2.2.2.1] at h
    have hi : ((E * M.Y (pAB 3 2 kk) 3 2 k : Nat) : Int) ≤ ((E * M.X (pAB 3 2 kk) 2 2 k + k : Nat) : Int) := by omega
    dsimp only [qB3, qAB3, sc, δ]; simp only [Int.natCast_add, Int.natCast_mul] at hi; omega
  have hirA0 : pA0 ≤ 1 * (qA0 + qAB0) + δ := by
    have h := hKir0 k (le_listMax (by simp [ks])); dsimp only at h; rw [Nat.one_mul] at h
    have hi : ((E * M.Pay (pAB 1 3 kk) 1 1 k : Nat) : Int) ≤ ((E * M.X (pAB 1 3 kk) 1 1 k + k : Nat) : Int) := by omega
    dsimp only [pA0, qA0, qAB0, sc, δ]; simp only [Int.natCast_add, Int.natCast_mul] at hi; omega
  have hirB2 : pB2 ≤ 1 * (qB2 + qAB2) + δ := by
    have h := hKir2 k (le_listMax (by simp [ks])); dsimp only at h; rw [Nat.one_mul] at h
    have hi : ((E * M.Pay (pAB 3 1 kk) 2 1 k : Nat) : Int) ≤ ((E * M.X (pAB 3 1 kk) 2 1 k + k : Nat) : Int) := by omega
    dsimp only [pB2, qB2, qAB2, sc, δ]; simp only [Int.natCast_add, Int.natCast_mul] at hi; omega
  have hdsic_A10 : 2 * (qA1 + qAB1) - pA1 + δ ≥ 2 * (qA0 + qAB0) - pA0 := by
    have h := hKd10 k (le_listMax (by simp [ks])); dsimp only at h
    have c1 : pAB 2 3 kk 1 2 = 1 := by unfold pAB ind; simp
    have c2 : pAB 1 3 kk 1 1 = 1 := by unfold pAB ind; simp
    have hcv : covvN 1 1 2 = 2 := by decide
    rw [c1, c2, hcv] at h; simp only [Nat.one_mul] at h
    have hi : ((E * (2 * M.X (pAB 1 3 kk) 1 1 k + M.Pay (pAB 2 3 kk) 1 2 k) : Nat) : Int) ≤
              ((E * (2 * M.X (pAB 2 3 kk) 1 2 k + M.Pay (pAB 1 3 kk) 1 1 k) + k : Nat) : Int) := by omega
    dsimp only [qA1, qAB1, pA1, qA0, qAB0, pA0, sc, δ]; simp only [Int.natCast_add, Int.natCast_mul, Int.mul_add] at hi
    have h2 : ((2 : Nat) : Int) = 2 := rfl; rw [h2] at hi
    have e1 : (E : Int) * (2 * (M.X (pAB 1 3 kk) 1 1 k : Int)) = 2 * ((E : Int) * (M.X (pAB 1 3 kk) 1 1 k : Int)) := by ac_rfl
    have e2 : (E : Int) * (2 * (M.X (pAB 2 3 kk) 1 2 k : Int)) = 2 * ((E : Int) * (M.X (pAB 2 3 kk) 1 2 k : Int)) := by ac_rfl
    omega
  have hdsic_A41 : 3 * (qA4 + qAB4) - pA4 + δ ≥ 3 * (qA1 + qAB1) - pA1 := by
    have h := hKd41 k (le_listMax (by simp [ks])); dsimp only at h
    have c1 : pAB 3 3 kk 1 3 = 1 := by unfold pAB ind; simp
    have c2 : pAB 2 3 kk 1 2 = 1 := by unfold pAB ind; simp
    have hcv : covvN 1 1 3 = 3 := by decide
    rw [c1, c2, hcv] at h; simp only [Nat.one_mul] at h
    have hi : ((E * (3 * M.X (pAB 2 3 kk) 1 2 k + M.Pay (pAB 3 3 kk) 1 3 k) : Nat) : Int) ≤
              ((E * (3 * M.X (pAB 3 3 kk) 1 3 k + M.Pay (pAB 2 3 kk) 1 2 k) + k : Nat) : Int) := by omega
    dsimp only [qA4, qAB4, pA4, qA1, qAB1, pA1, sc, δ]; simp only [Int.natCast_add, Int.natCast_mul, Int.mul_add] at hi
    have h3 : ((3 : Nat) : Int) = 3 := rfl; rw [h3] at hi
    have e1 : (E : Int) * (3 * (M.X (pAB 2 3 kk) 1 2 k : Int)) = 3 * ((E : Int) * (M.X (pAB 2 3 kk) 1 2 k : Int)) := by ac_rfl
    have e2 : (E : Int) * (3 * (M.X (pAB 3 3 kk) 1 3 k : Int)) = 3 * ((E : Int) * (M.X (pAB 3 3 kk) 1 3 k : Int)) := by ac_rfl
    omega
  have hdsic_B32 : 2 * (qB3 + qAB3) - pB3 + δ ≥ 2 * (qB2 + qAB2) - pB2 := by
    have h := hKd32 k (le_listMax (by simp [ks])); dsimp only at h
    have c1 : pAB 3 2 kk 2 2 = 1 := by unfold pAB ind; simp
    have c2 : pAB 3 1 kk 2 1 = 1 := by unfold pAB ind; simp
    have hcv : covvN 2 2 2 = 2 := by decide
    rw [c1, c2, hcv] at h; simp only [Nat.one_mul] at h
    have hi : ((E * (2 * M.X (pAB 3 1 kk) 2 1 k + M.Pay (pAB 3 2 kk) 2 2 k) : Nat) : Int) ≤
              ((E * (2 * M.X (pAB 3 2 kk) 2 2 k + M.Pay (pAB 3 1 kk) 2 1 k) + k : Nat) : Int) := by omega
    dsimp only [qB3, qAB3, pB3, qB2, qAB2, pB2, sc, δ]; simp only [Int.natCast_add, Int.natCast_mul, Int.mul_add] at hi
    have h2 : ((2 : Nat) : Int) = 2 := rfl; rw [h2] at hi
    have e1 : (E : Int) * (2 * (M.X (pAB 3 1 kk) 2 1 k : Int)) = 2 * ((E : Int) * (M.X (pAB 3 1 kk) 2 1 k : Int)) := by ac_rfl
    have e2 : (E : Int) * (2 * (M.X (pAB 3 2 kk) 2 2 k : Int)) = 2 * ((E : Int) * (M.X (pAB 3 2 kk) 2 2 k : Int)) := by ac_rfl
    omega
  have hdsic_B43 : 3 * (qB4 + qAB4) - pB4 + δ ≥ 3 * (qB3 + qAB3) - pB3 := by
    have h := hKd43 k (le_listMax (by simp [ks])); dsimp only at h
    have c1 : pAB 3 3 kk 2 3 = 1 := by unfold pAB ind; simp
    have c2 : pAB 3 2 kk 2 2 = 1 := by unfold pAB ind; simp
    have hcv : covvN 2 2 3 = 3 := by decide
    rw [c1, c2, hcv] at h; simp only [Nat.one_mul] at h
    have hi : ((E * (3 * M.X (pAB 3 2 kk) 2 2 k + M.Pay (pAB 3 3 kk) 2 3 k) : Nat) : Int) ≤
              ((E * (3 * M.X (pAB 3 3 kk) 2 3 k + M.Pay (pAB 3 2 kk) 2 2 k) + k : Nat) : Int) := by omega
    dsimp only [qB4, qAB4, pB4, qB3, qAB3, pB3, sc, δ]; simp only [Int.natCast_add, Int.natCast_mul, Int.mul_add] at hi
    have h3 : ((3 : Nat) : Int) = 3 := rfl; rw [h3] at hi
    have e1 : (E : Int) * (3 * (M.X (pAB 3 2 kk) 2 2 k : Int)) = 3 * ((E : Int) * (M.X (pAB 3 2 kk) 2 2 k : Int)) := by ac_rfl
    have e2 : (E : Int) * (3 * (M.X (pAB 3 3 kk) 2 3 k : Int)) = 3 * ((E : Int) * (M.X (pAB 3 3 kk) 2 3 k : Int)) := by ac_rfl
    omega
  have hdsic_S59 : 1 * qS5 - pS5 + δ ≥ 1 * q2_9 - p2_9 := by
    have h := hKd59 k (le_listMax (by simp [ks])); dsimp only at h
    have c1 : pS 1 1 1 1 = 1 := by decide
    have c2 : p9 3 2 = 1 := by decide
    have hcv : covvN 3 1 1 = 1 := by decide
    rw [c1, c2, hcv] at h; simp only [Nat.one_mul] at h
    have hi : ((E * (M.X p9 3 2 k + M.Pay (pS 1 1) 1 1 k) : Nat) : Int) ≤
              ((E * (M.X (pS 1 1) 1 1 k + M.Pay p9 3 2 k) + k : Nat) : Int) := by omega
    dsimp only [qS5, pS5, q2_9, p2_9, sc, δ]; simp only [Int.natCast_add, Int.natCast_mul, Int.mul_add] at hi; omega
  have hdsic_S79 : 1 * qS7 - pS7 + δ ≥ 1 * q2_9 - p2_9 := by
    have h := hKd79 k (le_listMax (by simp [ks])); dsimp only at h
    have c1 : pS 2 1 2 1 = 1 := by decide
    have c2 : p9 3 2 = 1 := by decide
    have hcv : covvN 3 2 1 = 1 := by decide
    rw [c1, c2, hcv] at h; simp only [Nat.one_mul] at h
    have hi : ((E * (M.X p9 3 2 k + M.Pay (pS 2 1) 2 1 k) : Nat) : Int) ≤
              ((E * (M.X (pS 2 1) 2 1 k + M.Pay p9 3 2 k) + k : Nat) : Int) := by omega
    dsimp only [qS7, pS7, q2_9, p2_9, sc, δ]; simp only [Int.natCast_add, Int.natCast_mul, Int.mul_add] at hi; omega
  have hdsic_9ch2 : 2 * (2 * q2_9 - p2_9) + δ ≥ 2 * qG_ch2 - PG2 := by
    have h := hKd9c k (le_listMax (by simp [ks])); dsimp only at h
    have c1 : p9 3 2 = 1 := by decide
    have c2 : pCh 0 3 3 = 2 := by decide
    have hcv : covvN 3 3 2 = 2 := by decide
    rw [c1, c2, hcv] at h; simp only [Nat.one_mul] at h
    have hi : ((E * (2 * M.X (pCh 0) 3 3 k + 2 * M.Pay p9 3 2 k) : Nat) : Int) ≤
              ((E * (2 * (2 * M.X p9 3 2 k) + M.Pay (pCh 0) 3 3 k) + k : Nat) : Int) := by omega
    dsimp only [q2_9, p2_9, qG_ch2, PG2, sc, δ]; simp only [Int.natCast_add, Int.natCast_mul, Int.mul_add] at hi
    have h2 : ((2 : Nat) : Int) = 2 := rfl; rw [h2] at hi
    have e1 : (E : Int) * (2 * (M.X (pCh 0) 3 3 k : Int)) = 2 * ((E : Int) * (M.X (pCh 0) 3 3 k : Int)) := by ac_rfl
    have e2 : (E : Int) * (2 * (M.Pay p9 3 2 k : Int)) = 2 * ((E : Int) * (M.Pay p9 3 2 k : Int)) := by ac_rfl
    have e3 : (E : Int) * (2 * (2 * (M.X p9 3 2 k : Int))) = 4 * ((E : Int) * (M.X p9 3 2 k : Int)) := by
      have h4 : (4 : Int) = 2 * 2 := rfl; rw [h4]; ac_rfl
    omega
  -- Chain telescoping via `chain_agg_slack`
  let s : Nat → Int := fun j => 3 * sc (M.X (pCh j) 3 3 k) - sc (M.Pay (pCh j) 3 3 k)
  have hch_step : ∀ j, j < N - 3 → ((j : Int) + 3) * s j + δ ≥ 2 * ((j : Int) + 2) * s (j + 1) := by
    intro j hj
    have h := hKch j hj k (le_listMax (by simp [ks]))
    have hi : ((E * ((j + 2) * (2 * 3 * M.X (pCh (j + 1)) 3 3 k) + (j + 3) * M.Pay (pCh j) 3 3 k) : Nat) : Int) ≤
              ((E * ((j + 3) * (3 * M.X (pCh j) 3 3 k) + (j + 2) * (2 * M.Pay (pCh (j + 1)) 3 3 k)) + k : Nat) : Int) := by omega
    dsimp only [s, sc, δ]
    simp only [Int.natCast_add, Int.natCast_mul, Int.mul_add] at hi
    rw [Int.mul_sub, Int.mul_sub]
    have h2 : ((2 : Nat) : Int) = 2 := rfl; have h3 : ((3 : Nat) : Int) = 3 := rfl; rw [h2, h3] at hi
    have a1 : (E : Int) * (((j : Int) + 2) * (2 * 3 * (M.X (pCh (j + 1)) 3 3 k : Int))) =
              2 * ((j : Int) + 2) * (3 * ((E : Int) * (M.X (pCh (j + 1)) 3 3 k : Int))) := by ac_rfl
    have a2 : (E : Int) * (((j : Int) + 3) * (M.Pay (pCh j) 3 3 k : Int)) =
              ((j : Int) + 3) * ((E : Int) * (M.Pay (pCh j) 3 3 k : Int)) := by ac_rfl
    have a3 : (E : Int) * (((j : Int) + 3) * (3 * (M.X (pCh j) 3 3 k : Int))) =
              ((j : Int) + 3) * (3 * ((E : Int) * (M.X (pCh j) 3 3 k : Int))) := by ac_rfl
    have a4 : (E : Int) * (((j : Int) + 2) * (2 * (M.Pay (pCh (j + 1)) 3 3 k : Int))) =
              2 * ((j : Int) + 2) * ((E : Int) * (M.Pay (pCh (j + 1)) 3 3 k : Int)) := by ac_rfl
    omega
  have hagg := chain_agg_slack s δ (by dsimp only [δ]; omega) (N - 3) hch_step
  have hend_step : s (N - 3) + δ ≥ ((N - 3 : Nat) + 2 : Int) * (3 * qAB4 - pA4 - pB4) := by
    have h := hKend k (le_listMax (by simp [ks])); dsimp only at h
    have hcv1 : covvN 1 3 3 = 0 := by decide
    have hcv2 : covvN 2 3 3 = 0 := by decide
    rw [hpCh_end, hpAB_A, hpAB_B, hcv1, hcv2] at h
    simp only [↓reduceIte, Nat.one_mul, Nat.zero_mul, Nat.mul_zero, Nat.zero_add, and_self] at h
    have hi : ((E * ((N - 1) * (3 * M.Y (pAB 3 3 kk) 3 3 k) + M.Pay (pCh (N - 3)) 3 3 k) : Nat) : Int) ≤
              ((E * (3 * M.X (pCh (N - 3)) 3 3 k + (N - 1) * (M.Pay (pAB 3 3 kk) 1 3 k + M.Pay (pAB 3 3 kk) 2 3 k)) + k : Nat) : Int) := by omega
    have hN1 : ((N - 1 : Nat) : Int) = ((N - 3 : Nat) : Int) + 2 := by omega
    dsimp only [s, qAB4, pA4, pB4, sc, δ]
    simp only [Int.natCast_add, Int.natCast_mul, Int.mul_add, Int.mul_sub] at hi ⊢
    have h3 : ((3 : Nat) : Int) = 3 := rfl; rw [h3, hN1] at hi
    have e1 : (E : Int) * ((((N - 3 : Nat) : Int) + 2) * (3 * (M.Y (pAB 3 3 kk) 3 3 k : Int))) =
              (((N - 3 : Nat) : Int) + 2) * (3 * ((E : Int) * (M.Y (pAB 3 3 kk) 3 3 k : Int))) := by ac_rfl
    have e2 : (E : Int) * (3 * (M.X (pCh (N - 3)) 3 3 k : Int)) = 3 * ((E : Int) * (M.X (pCh (N - 3)) 3 3 k : Int)) := by ac_rfl
    have e3 : (E : Int) * ((((N - 3 : Nat) : Int) + 2) * (M.Pay (pAB 3 3 kk) 1 3 k : Int)) =
              (((N - 3 : Nat) : Int) + 2) * ((E : Int) * (M.Pay (pAB 3 3 kk) 1 3 k : Int)) := by ac_rfl
    have e4 : (E : Int) * ((((N - 3 : Nat) : Int) + 2) * (M.Pay (pAB 3 3 kk) 2 3 k : Int)) =
              (((N - 3 : Nat) : Int) + 2) * ((E : Int) * (M.Pay (pAB 3 3 kk) 2 3 k : Int)) := by ac_rfl
    omega
  have hch_bound : 3 * qG_ch2 - PG2 + 4 * (2 ^ (N - 3) : Int) * δ ≥
      2 * (2 ^ (N - 3) : Int) * (3 * qAB4 - pA4 - pB4) := by
    have hp := pow2_pos (N - 3 + 1)
    have hm1 := Int.mul_le_mul_of_nonneg_left hend_step (Int.le_of_lt hp)
    have hpow : (2 ^ (N - 3 + 1) : Int) = 2 * (2 ^ (N - 3) : Int) := by rw [Int.pow_succ, Int.mul_comm]
    have hδ_nn : (0 : Int) ≤ δ := by dsimp only [δ]; omega
    have hδ_le : (2 ^ (N - 3 + 1) : Int) * δ ≤ (((N - 3 : Nat) : Int) + 2) * (2 ^ (N - 3 + 1) : Int) * δ := by
      have hm := Int.mul_le_mul_of_nonneg_right (show (1 : Int) ≤ ((N - 3 : Nat) : Int) + 2 by omega)
        (Int.mul_nonneg (Int.le_of_lt hp) hδ_nn)
      simp only [Int.one_mul, ← Int.mul_assoc] at hm; exact hm
    have hcomb : (((N - 3 : Nat) : Int) + 2) * (2 * (2 ^ (N - 3) : Int) * (3 * qAB4 - pA4 - pB4)) ≤
        (((N - 3 : Nat) : Int) + 2) * (s 0 + 4 * (2 ^ (N - 3) : Int) * δ) := by
      rw [Int.mul_add] at hm1 ⊢
      have eR : (2 ^ (N - 3 + 1) : Int) * ((((N - 3 : Nat) : Int) + 2) * (3 * qAB4 - pA4 - pB4)) =
                (((N - 3 : Nat) : Int) + 2) * (2 * (2 ^ (N - 3) : Int) * (3 * qAB4 - pA4 - pB4)) := by rw [hpow]; ac_rfl
      have eL : (((N - 3 : Nat) : Int) + 2) * (2 ^ (N - 3 + 1) : Int) * δ +
                (((N - 3 : Nat) : Int) + 2) * (2 ^ (N - 3 + 1) : Int) * δ =
                (((N - 3 : Nat) : Int) + 2) * (4 * (2 ^ (N - 3) : Int) * δ) := by
        rw [hpow, Int.mul_assoc (((N - 3 : Nat) : Int) + 2), ← Int.mul_add]
        congr 1
        have h22 : ∀ x : Int, 2 * x + 2 * x = 4 * x := fun x => by omega
        rw [Int.mul_assoc 2, Int.mul_assoc 4]; exact h22 ((2 ^ (N - 3) : Int) * δ)
      omega
    exact Int.le_of_mul_le_mul_left hcomb (by omega : (0 : Int) < ((N - 3 : Nat) : Int) + 2)
  have hdom : (9 + 26 * (2 ^ (N - 3) : Int)) * ((30 + 116 * (2 ^ (N - 3) : Int)) * δ) <
      (6 + 12 * (2 ^ (N - 3) : Int)) * μ := by
    have ht1 : (2 ^ (N - 3) : Int) ≥ 1 := pow2_pos (N - 3)
    dsimp only [μ, δ]
    have hposA : (9 + 26 * (2 ^ (N - 3) : Int)) * (30 + 116 * (2 ^ (N - 3) : Int)) * (k : Int) ≥ 0 := by
      have h1 : (9 + 26 * (2 ^ (N - 3) : Int)) ≥ 0 := by omega
      have h2 : (30 + 116 * (2 ^ (N - 3) : Int)) ≥ 0 := by omega
      exact Int.mul_nonneg (Int.mul_nonneg h1 h2) (by omega)
    have h6 : (1 : Int) ≤ 6 + 12 * (2 ^ (N - 3) : Int) := by omega
    have hmul := Int.mul_le_mul_of_nonneg_right h6 hposA
    simp only [Int.one_mul] at hmul
    rw [Int.mul_add, Int.mul_one, ← Int.mul_assoc]
    omega
  exact farkas_core_slack N D δ μ (by dsimp only [δ]; omega)
    qA0 qB0 qAB0 qG0 pA0 hqA0 hsim0 heff0 hirA0
    qA1 qB1 qAB1 qG1 pA1 hqA1 hsim1 heff1
    qA2 qB2 qAB2 qG2 pB2 hqB2 hsim2 heff2 hirB2
    qA3 qB3 qAB3 qG3 pB3 hqB3 hsim3 heff3
    qA4 qB4 qAB4 qG4 pA4 pB4 (by dsimp only [qG4, sc]; exact Int.mul_nonneg (by omega) (by omega)) hsim4
    qS5 qG5 pS5 qS7 qG7 pS7 (by dsimp only [pS5, sc]; exact Int.mul_nonneg (by omega) (by omega))
    (by dsimp only [pS7, sc]; exact Int.mul_nonneg (by omega) (by omega))
    hsim5 heff5 hsim7 heff7 q2_9 q3_9 p2_9 hsim9 heff9 qG_ch2 PG2 hsim_ch2 hch_bound
    hdsic_A10 hdsic_A41 hdsic_B32 hdsic_B43 hdsic_S59 hdsic_S79 hdsic_9ch2 hdom

end Pinch12_13

-- Zero-trust axiom audit (strictly standard Lean 4 kernel axioms ONLY)
#print axioms Pinch12_13.d26FullMech_isFNP_allK
#print axioms Pinch12_13.d26_mech_universal_sound
#print axioms Pinch12_13.d26_mech_universal_sound_allK
#print axioms Pinch12_13.farkas_ub_universal
#print axioms Pinch12_13.farkas_ub_real_R
#print axioms Pinch12_13.universal_m2_V3_fnp_pinch
