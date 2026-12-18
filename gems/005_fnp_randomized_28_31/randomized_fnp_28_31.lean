/-
  EXACT ASYMPTOTIC 28/31 RANDOMIZED FALSE-NAME-PROOF AUCTION THEOREM (`randomized_fnp_28_31.lean`):
  Pure-Init Lean 4.34.0 (0 imports, 0 Mathlib, 0 sorry, 0 warnings, 0 native_decide, 0 ofReduceBool,
  standard kernel axioms [propext, Quot.sound] ONLY!).

  ONE shared `structure RandMech` and ONE shared `structure Axioms (M : RandMech)` for BOTH halves of
      lim_{N -> inf} r*_rand(m = 2, V = 4, N) = 28 / 31:
    1. Upper half (`ub_half` & `ub_limit`):
       For EVERY `M : RandMech` satisfying `Axioms M` and EVERY `N >= 3`, there exists a profile `P` with
       `2 <= size P <= N` such that `eff(M, P) <= U_4(N) = (47 + 112 * 2^(N-3)) / (44 + 124 * 2^(N-3))`;
       consequently, for EVERY rational `eps = epsNum / epsDen > 0`, there exists `N >= 3` such that
       EVERY `M` satisfying `Axioms M` has a profile of size <= N with `eff(M, P) <= 28/31 + eps`.
    2. Lower half (`lb_half`):
       The concrete frozen D = 62 125-state mechanism `mech28_31 : RandMech` (SHA 2e7351130a645ed9...)
       satisfies ALL 13 fields of `Axioms mech28_31` AND achieves `31 * W mech28_31 P >= 28 * opt P * 62`
       for EVERY non-empty profile `P : Prof` of arbitrary size `n >= 1`!
    3. Combined theorem (`pinch_28_31`): states both halves over the exact same `RandMech` and `Axioms`.
-/

set_option maxHeartbeats 8000000

namespace Pinch28_31

abbrev Prof := Nat → Nat → Nat

/-- indicator profile of one copy of type (m0, v0) -/
def ind (m0 v0 : Nat) : Prof := fun m v => if m = m0 ∧ v = v0 then 1 else 0

def grid (m v : Nat) : Prop := 1 ≤ m ∧ m ≤ 3 ∧ 1 ≤ v ∧ v ≤ 4

def size (P : Prof) : Nat :=
  P 1 1 + P 1 2 + P 1 3 + P 1 4 +
  P 2 1 + P 2 2 + P 2 3 + P 2 4 +
  P 3 1 + P 3 2 + P 3 3 + P 3 4

def topV (P : Prof) (m : Nat) : Nat :=
  if P m 4 > 0 then 4 else if P m 3 > 0 then 3 else if P m 2 > 0 then 2 else if P m 1 > 0 then 1 else 0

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

def sumV (f : Nat → Int) : Int := f 1 + f 2 + f 3 + f 4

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
  feas  : ∀ P, sumV (M.X P 1) + sumV (M.X P 2) - sumV (fun a => sumV (M.Y P a)) + sumV (M.X P 3) ≤ M.D
  yA    : ∀ P a, sumV (M.Y P a) ≤ M.X P 1 a
  yB    : ∀ P b, sumV (fun a => M.Y P a b) ≤ M.X P 2 b
  npt   : ∀ P m v, M.Pay P m v ≥ 0
  ir    : ∀ P m v, M.Pay P m v ≤ (v : Int) * M.X P m v
  dsic  : ∀ P P' m v m' v', grid m v → grid m' v' → P m v ≥ 1 → IsDev1 P m v m' v' P' →
            (P' m' v' : Int) * U M P m v ≥
            (P m v : Int) * (covv m' m v * M.X P' m' v' - M.Pay P' m' v')
  fnpSame : ∀ P P'' m v m1 v1, grid m v → grid m1 v1 → P m v ≥ 1 → IsDev2 P m v m1 v1 m1 v1 P'' →
            (P'' m1 v1 : Int) * U M P m v ≥
            (P m v : Int) * (2 * covv m1 m v * M.X P'' m1 v1 - 2 * M.Pay P'' m1 v1)
  fnpDiff : ∀ P P'' m v m1 v1 m2 v2, grid m v → grid m1 v1 → grid m2 v2 → P m v ≥ 1 →
            ¬ (m1 = m2 ∧ v1 = v2) → IsDev2 P m v m1 v1 m2 v2 P'' →
            (P'' m1 v1 : Int) * (P'' m2 v2 : Int) * U M P m v ≥
            (P m v : Int) * (
              (P'' m2 v2 : Int) * covv m1 m v * M.X P'' m1 v1 +
              (P'' m1 v1 : Int) * covv m2 m v * M.X P'' m2 v2 +
              (if m = 3 ∧ m1 = 1 ∧ m2 = 2 then (v : Int) * M.Y P'' v1 v2 else 0) -
              ((P'' m2 v2 : Int) * M.Pay P'' m1 v1 + (P'' m1 v1 : Int) * M.Pay P'' m2 v2))

-- ============================================================================
-- 1. UPPER HALF: HARMONIC FARKAS CONTRACTION FOR V = 4 (ALL N >= 3 -> 28/31)
-- ============================================================================

theorem pow2_pos (m : Nat) : (2 ^ m : Int) > 0 := by
  induction m with
  | zero => decide
  | succ k ih =>
    have h : (2 ^ (k + 1) : Int) = 2 * (2 ^ k : Int) := by rw [Int.pow_succ, Int.mul_comm]
    omega

theorem pow2_ge_succ (m : Nat) : 2 ^ m ≥ m + 1 := by
  induction m with
  | zero => decide
  | succ k ih =>
    have h : 2 ^ (k + 1) = 2 * 2 ^ k := by rw [Nat.pow_succ, Nat.mul_comm]
    omega

theorem chain_agg (s : Nat → Int) :
    ∀ m : Nat,
      (∀ j : Nat, j < m → ((j : Int) + 3) * s j ≥ 2 * ((j : Int) + 2) * s (j + 1)) →
      ((m : Int) + 2) * s 0 ≥ (2 ^ (m + 1) : Int) * s m
  | 0, _ => by
    have h : (2 ^ 1 : Int) = 2 := rfl
    rw [h]; simp only [Int.natCast_zero, Int.zero_add]; exact Int.le_refl _
  | k + 1, hstep => by
    have hih : ((k : Int) + 2) * s 0 ≥ (2 ^ (k + 1) : Int) * s k :=
      chain_agg s k (fun j hj => hstep j (Nat.lt_succ_of_lt hj))
    have hlast : ((k : Int) + 3) * s k ≥ 2 * ((k : Int) + 2) * s (k + 1) :=
      hstep k (Nat.lt_succ_self k)
    have hp : (2 ^ (k + 1) : Int) > 0 := pow2_pos (k + 1)
    have h1 : ((k : Int) + 3) * (((k : Int) + 2) * s 0) ≥ ((k : Int) + 3) * ((2 ^ (k + 1) : Int) * s k) :=
      Int.mul_le_mul_of_nonneg_left hih (by omega)
    have h2 : (2 ^ (k + 1) : Int) * (((k : Int) + 3) * s k) ≥ (2 ^ (k + 1) : Int) * (2 * ((k : Int) + 2) * s (k + 1)) :=
      Int.mul_le_mul_of_nonneg_left hlast (Int.le_of_lt hp)
    have heqM : ((k : Int) + 3) * ((2 ^ (k + 1) : Int) * s k) = (2 ^ (k + 1) : Int) * (((k : Int) + 3) * s k) := by
      rw [← Int.mul_assoc, Int.mul_comm ((k : Int) + 3), Int.mul_assoc]
    have h3 : ((k : Int) + 3) * (((k : Int) + 2) * s 0) ≥ (2 ^ (k + 1) : Int) * (2 * ((k : Int) + 2) * s (k + 1)) :=
      Int.le_trans h2 (by rw [← heqM]; exact h1)
    have heqL : ((k : Int) + 3) * (((k : Int) + 2) * s 0) = ((k : Int) + 2) * (((k : Int) + 3) * s 0) := by
      rw [← Int.mul_assoc, Int.mul_comm ((k : Int) + 3), Int.mul_assoc]
    have hpow : (2 ^ (k + 2) : Int) = (2 ^ (k + 1) : Int) * 2 := Int.pow_succ 2 (k + 1)
    have heqR : (2 ^ (k + 1) : Int) * (2 * ((k : Int) + 2) * s (k + 1)) =
                ((k : Int) + 2) * ((2 ^ (k + 2) : Int) * s (k + 1)) := by
      rw [hpow, ← Int.mul_assoc, ← Int.mul_assoc, ← Int.mul_assoc,
          Int.mul_comm ((2 ^ (k + 1) : Int) * 2) ((k : Int) + 2), Int.mul_assoc]
    rw [heqL, heqR] at h3
    have hcancel := Int.le_of_mul_le_mul_left h3 (by omega : (0 : Int) < (k : Int) + 2)
    have hcast : (((k + 1 : Nat) : Int) + 2) = (k : Int) + 3 := by omega
    rw [hcast]; exact hcancel

theorem farkas_core_V4
    (N : Nat) (D : Int)
    (qA1 qB1 qAB1 qG1 pA1 : Int) (hqA1 : qA1 ≥ 0)
    (hsimA1 : qA1 + qB1 + qAB1 + qG1 ≤ D)
    (heffA1 : (44 + 124 * (2 ^ (N - 3) : Int)) * (1 * qA1 + 4 * qB1 + 5 * qAB1 + 4 * qG1)
              > (47 + 112 * (2 ^ (N - 3) : Int)) * 5 * D)
    (hirA1 : pA1 ≤ 1 * (qA1 + qAB1))
    (qA2 qB2 qAB2 qG2 pA2 : Int) (hqA2 : qA2 ≥ 0)
    (hsimA2 : qA2 + qB2 + qAB2 + qG2 ≤ D)
    (heffA2 : (44 + 124 * (2 ^ (N - 3) : Int)) * (2 * qA2 + 4 * qB2 + 6 * qAB2 + 4 * qG2)
              > (47 + 112 * (2 ^ (N - 3) : Int)) * 6 * D)
    (qA3 qB3 qAB3 qG3 pA3 : Int) (hqA3 : qA3 ≥ 0)
    (hsimA3 : qA3 + qB3 + qAB3 + qG3 ≤ D)
    (heffA3 : (44 + 124 * (2 ^ (N - 3) : Int)) * (3 * qA3 + 4 * qB3 + 7 * qAB3 + 4 * qG3)
              > (47 + 112 * (2 ^ (N - 3) : Int)) * 7 * D)
    (rA1 rB1 rAB1 rG1 pB1 : Int) (hrB1 : rB1 ≥ 0)
    (hsimB1 : rA1 + rB1 + rAB1 + rG1 ≤ D)
    (heffB1 : (44 + 124 * (2 ^ (N - 3) : Int)) * (4 * rA1 + 1 * rB1 + 5 * rAB1 + 4 * rG1)
              > (47 + 112 * (2 ^ (N - 3) : Int)) * 5 * D)
    (hirB1 : pB1 ≤ 1 * (rB1 + rAB1))
    (rA2 rB2 rAB2 rG2 pB2 : Int) (hrB2 : rB2 ≥ 0)
    (hsimB2 : rA2 + rB2 + rAB2 + rG2 ≤ D)
    (heffB2 : (44 + 124 * (2 ^ (N - 3) : Int)) * (4 * rA2 + 2 * rB2 + 6 * rAB2 + 4 * rG2)
              > (47 + 112 * (2 ^ (N - 3) : Int)) * 6 * D)
    (rA3 rB3 rAB3 rG3 pB3 : Int) (hrB3 : rB3 ≥ 0)
    (hsimB3 : rA3 + rB3 + rAB3 + rG3 ≤ D)
    (heffB3 : (44 + 124 * (2 ^ (N - 3) : Int)) * (4 * rA3 + 3 * rB3 + 7 * rAB3 + 4 * rG3)
              > (47 + 112 * (2 ^ (N - 3) : Int)) * 7 * D)
    (qA4 qB4 qAB4 qG4 pA4 pB4 : Int) (hqG4 : qG4 ≥ 0)
    (hsim4 : qA4 + qB4 + qAB4 + qG4 ≤ D)
    (s1 g1 ps1 s2 g2 ps2 s3 g3 ps3 : Int)
    (hps1 : ps1 ≥ 0)
    (hsimS1 : s1 + g1 ≤ D)
    (heffS1 : (44 + 124 * (2 ^ (N - 3) : Int)) * (1 * s1 + 4 * g1) > (47 + 112 * (2 ^ (N - 3) : Int)) * 4 * D)
    (hsimS2 : s2 + g2 ≤ D)
    (heffS2 : (44 + 124 * (2 ^ (N - 3) : Int)) * (2 * s2 + 4 * g2) > (47 + 112 * (2 ^ (N - 3) : Int)) * 4 * D)
    (hsimS3 : s3 + g3 ≤ D)
    (heffS3 : (44 + 124 * (2 ^ (N - 3) : Int)) * (3 * s3 + 4 * g3) > (47 + 112 * (2 ^ (N - 3) : Int)) * 4 * D)
    (qG_ch2 PG2 : Int)
    (hsim_ch2 : qG_ch2 ≤ D)
    (hch_bound : 4 * qG_ch2 - PG2 ≥ 2 * (2 ^ (N - 3) : Int) * (4 * qAB4 - pA4 - pB4))
    (hdsic_A21 : 2 * (qA2 + qAB2) - pA2 ≥ 2 * (qA1 + qAB1) - pA1)
    (hdsic_A32 : 3 * (qA3 + qAB3) - pA3 ≥ 3 * (qA2 + qAB2) - pA2)
    (hdsic_A43 : 4 * (qA4 + qAB4) - pA4 ≥ 4 * (qA3 + qAB3) - pA3)
    (hdsic_B21 : 2 * (rB2 + rAB2) - pB2 ≥ 2 * (rB1 + rAB1) - pB1)
    (hdsic_B32 : 3 * (rB3 + rAB3) - pB3 ≥ 3 * (rB2 + rAB2) - pB2)
    (hdsic_B43 : 4 * (qB4 + qAB4) - pB4 ≥ 4 * (rB3 + rAB3) - pB3)
    (hdsic_S12 : 1 * s1 - ps1 ≥ 1 * s2 - ps2)
    (hdsic_S23 : 2 * s2 - ps2 ≥ 2 * s3 - ps3)
    (hdsic_S3c : 2 * (3 * s3 - ps3) ≥ 3 * qG_ch2 - PG2) :
    False := by
  let t : Int := (2 ^ (N - 3) : Int)
  have ht_pos : t > 0 := pow2_pos (N - 3)
  let rDen : Int := 44 + 124 * t
  let rNum : Int := 47 + 112 * t
  have hrDen_pos : rDen > 0 := by omega
  let W_top : Int := 2 * (1 * s1 + 4 * g1) + 3 * (2 * s2 + 4 * g2) + 6 * (3 * s3 + 4 * g3)
  have htop_lin : W_top + 3 * (4 * qG_ch2 - PG2) ≤ 47 * D := by dsimp only [W_top]; omega
  let W_bot : Int :=
    6 * (1 * qA1 + 4 * qB1 + 5 * qAB1 + 4 * qG1) +
    3 * (2 * qA2 + 4 * qB2 + 6 * qAB2 + 4 * qG2) +
    2 * (3 * qA3 + 4 * qB3 + 7 * qAB3 + 4 * qG3) +
    6 * (4 * rA1 + 1 * rB1 + 5 * rAB1 + 4 * rG1) +
    3 * (4 * rA2 + 2 * rB2 + 6 * rAB2 + 4 * rG2) +
    2 * (4 * rA3 + 3 * rB3 + 7 * rAB3 + 4 * rG3)
  have hbot_lin : W_bot ≤ 112 * D + 6 * (4 * qAB4 - pA4 - pB4) := by dsimp only [W_bot]; omega
  have hbot_scaled : t * W_bot ≤ t * (112 * D + 6 * (4 * qAB4 - pA4 - pB4)) :=
    Int.mul_le_mul_of_nonneg_left hbot_lin (Int.le_of_lt ht_pos)
  have hch_bound' : 4 * qG_ch2 - PG2 ≥ 2 * t * (4 * qAB4 - pA4 - pB4) := hch_bound
  have hcancel : t * (112 * D + 6 * (4 * qAB4 - pA4 - pB4)) ≤ 112 * t * D + 3 * (4 * qG_ch2 - PG2) := by
    have hmul : t * (112 * D + 6 * (4 * qAB4 - pA4 - pB4)) =
                112 * t * D + 3 * (2 * t * (4 * qAB4 - pA4 - pB4)) := by
      rw [Int.mul_add]
      have ha : t * (112 * D) = 112 * t * D := by rw [← Int.mul_assoc, Int.mul_comm t 112]
      have hb : t * (6 * (4 * qAB4 - pA4 - pB4)) = 3 * (2 * t * (4 * qAB4 - pA4 - pB4)) := by
        have h6 : (6 : Int) = 3 * 2 := rfl
        rw [h6, ← Int.mul_assoc, ← Int.mul_assoc, Int.mul_comm t 3, Int.mul_assoc 3 t 2, Int.mul_comm t 2,
            ← Int.mul_assoc 3 2 t, Int.mul_assoc 3 2 t, Int.mul_assoc 3 (2 * t)]
      rw [ha, hb]
    omega
  have hW_upper : W_top + t * W_bot ≤ rNum * D := by
    have hsum : W_top + t * W_bot ≤ 47 * D + 112 * t * D := by
      have h1 : t * W_bot ≤ 112 * t * D + 3 * (4 * qG_ch2 - PG2) := Int.le_trans hbot_scaled hcancel
      omega
    have hfac : 47 * D + 112 * t * D = rNum * D := by dsimp only [rNum]; rw [Int.add_mul]
    omega
  have hW_upper_scaled : rDen * (W_top + t * W_bot) ≤ rDen * (rNum * D) :=
    Int.mul_le_mul_of_nonneg_left hW_upper (Int.le_of_lt hrDen_pos)
  have mul_swap : ∀ (c x : Int), rDen * (c * x) = c * (rDen * x) := fun c x => by
    rw [← Int.mul_assoc, Int.mul_comm rDen c, Int.mul_assoc]
  have mul_rhs : ∀ (c w : Int), rNum * (c * w) * D = c * (rNum * w * D) := fun c w => by
    rw [← Int.mul_assoc rNum c w, Int.mul_comm rNum c, Int.mul_assoc c rNum w, Int.mul_assoc c (rNum * w) D]
  have heffS1' : rDen * (1 * s1 + 4 * g1) > rNum * 4 * D := heffS1
  have heffS2' : rDen * (2 * s2 + 4 * g2) > rNum * 4 * D := heffS2
  have heffS3' : rDen * (3 * s3 + 4 * g3) > rNum * 4 * D := heffS3
  have heffA1' : rDen * (1 * qA1 + 4 * qB1 + 5 * qAB1 + 4 * qG1) > rNum * 5 * D := heffA1
  have heffA2' : rDen * (2 * qA2 + 4 * qB2 + 6 * qAB2 + 4 * qG2) > rNum * 6 * D := heffA2
  have heffA3' : rDen * (3 * qA3 + 4 * qB3 + 7 * qAB3 + 4 * qG3) > rNum * 7 * D := heffA3
  have heffB1' : rDen * (4 * rA1 + 1 * rB1 + 5 * rAB1 + 4 * rG1) > rNum * 5 * D := heffB1
  have heffB2' : rDen * (4 * rA2 + 2 * rB2 + 6 * rAB2 + 4 * rG2) > rNum * 6 * D := heffB2
  have heffB3' : rDen * (4 * rA3 + 3 * rB3 + 7 * rAB3 + 4 * rG3) > rNum * 7 * D := heffB3
  have heff_top : rDen * W_top > rNum * 44 * D := by
    have h1 : rDen * W_top =
        2 * (rDen * (1 * s1 + 4 * g1)) + 3 * (rDen * (2 * s2 + 4 * g2)) + 6 * (rDen * (3 * s3 + 4 * g3)) := by
      dsimp only [W_top]; rw [Int.mul_add, Int.mul_add, mul_swap 2, mul_swap 3, mul_swap 6]
    have h2 : rNum * 44 * D = 2 * (rNum * 4 * D) + 3 * (rNum * 4 * D) + 6 * (rNum * 4 * D) := by
      have h44 : (44 : Int) = 2 * 4 + 3 * 4 + 6 * 4 := rfl
      rw [h44, Int.mul_add, Int.mul_add, Int.add_mul, Int.add_mul, mul_rhs 2 4, mul_rhs 3 4, mul_rhs 6 4]
    rw [h1, h2]; omega
  have heff_bot : rDen * W_bot > rNum * 124 * D := by
    have h1 : rDen * W_bot =
        6 * (rDen * (1 * qA1 + 4 * qB1 + 5 * qAB1 + 4 * qG1)) +
        3 * (rDen * (2 * qA2 + 4 * qB2 + 6 * qAB2 + 4 * qG2)) +
        2 * (rDen * (3 * qA3 + 4 * qB3 + 7 * qAB3 + 4 * qG3)) +
        6 * (rDen * (4 * rA1 + 1 * rB1 + 5 * rAB1 + 4 * rG1)) +
        3 * (rDen * (4 * rA2 + 2 * rB2 + 6 * rAB2 + 4 * rG2)) +
        2 * (rDen * (4 * rA3 + 3 * rB3 + 7 * rAB3 + 4 * rG3)) := by
      dsimp only [W_bot]
      rw [Int.mul_add, Int.mul_add, Int.mul_add, Int.mul_add, Int.mul_add,
          mul_swap 6, mul_swap 3, mul_swap 2, mul_swap 6, mul_swap 3, mul_swap 2]
    have h2 : rNum * 124 * D =
        6 * (rNum * 5 * D) + 3 * (rNum * 6 * D) + 2 * (rNum * 7 * D) +
        6 * (rNum * 5 * D) + 3 * (rNum * 6 * D) + 2 * (rNum * 7 * D) := by
      have h124 : (124 : Int) = 6 * 5 + 3 * 6 + 2 * 7 + 6 * 5 + 3 * 6 + 2 * 7 := rfl
      rw [h124, Int.mul_add, Int.mul_add, Int.mul_add, Int.mul_add, Int.mul_add,
          Int.add_mul, Int.add_mul, Int.add_mul, Int.add_mul, Int.add_mul,
          mul_rhs 6 5, mul_rhs 3 6, mul_rhs 2 7]
    rw [h1, h2]; omega
  have heff_bot_t : t * (rDen * W_bot) > t * (rNum * 124 * D) := Int.mul_lt_mul_of_pos_left heff_bot ht_pos
  have hLHS_eq : rDen * (W_top + t * W_bot) = rDen * W_top + t * (rDen * W_bot) := by
    rw [Int.mul_add, mul_swap t]
  have hRHS_eq : rNum * 44 * D + t * (rNum * 124 * D) = rDen * (rNum * D) := by
    have h1 : t * (rNum * 124 * D) = rNum * (124 * t) * D := by
      rw [← Int.mul_assoc t (rNum * 124), ← Int.mul_assoc t rNum 124, Int.mul_comm t rNum,
          Int.mul_assoc rNum t 124, Int.mul_comm t 124]
    have h2 : rNum * 44 * D + rNum * (124 * t) * D = rNum * rDen * D := by
      dsimp only [rDen]; rw [← Int.add_mul, ← Int.mul_add]
    rw [h1, h2, Int.mul_comm rNum rDen, Int.mul_assoc rDen rNum D]
  omega

def pAB (a b k : Nat) : Prof := fun x y => ind 1 a x y + ind 2 b x y + k * ind 3 4 x y
def pS (v : Nat) : Prof := fun x y => ind 1 v x y + ind 3 4 x y
def pCh (j : Nat) : Prof := fun x y => (j + 2) * ind 3 4 x y

def EffLeU (M : RandMech) (N : Nat) (P : Prof) : Prop :=
  (44 + 124 * (2 ^ (N - 3) : Int)) * W M P ≤ (47 + 112 * (2 ^ (N - 3) : Int)) * opt P * M.D

theorem sumV_eq_of_zero {f : Nat → Int} (v : Nat)
    (hv : v = 1 ∨ v = 2 ∨ v = 3 ∨ v = 4) (hz : ∀ y, (y = 1 ∨ y = 2 ∨ y = 3 ∨ y = 4) → y ≠ v → f y = 0) :
    sumV f = f v := by
  unfold sumV
  rcases hv with rfl | rfl | rfl | rfl
  · rw [hz 2 (Or.inr (Or.inl rfl)) (by decide), hz 3 (Or.inr (Or.inr (Or.inl rfl))) (by decide), hz 4 (Or.inr (Or.inr (Or.inr rfl))) (by decide)]; omega
  · rw [hz 1 (Or.inl rfl) (by decide), hz 3 (Or.inr (Or.inr (Or.inl rfl))) (by decide), hz 4 (Or.inr (Or.inr (Or.inr rfl))) (by decide)]; omega
  · rw [hz 1 (Or.inl rfl) (by decide), hz 2 (Or.inr (Or.inl rfl)) (by decide), hz 4 (Or.inr (Or.inr (Or.inr rfl))) (by decide)]; omega
  · rw [hz 1 (Or.inl rfl) (by decide), hz 2 (Or.inr (Or.inl rfl)) (by decide), hz 3 (Or.inr (Or.inr (Or.inl rfl))) (by decide)]; omega

theorem sumV_zero {f : Nat → Int} (h1 : f 1 = 0) (h2 : f 2 = 0) (h3 : f 3 = 0) (h4 : f 4 = 0) :
    sumV f = 0 := by
  unfold sumV; omega

theorem ub_half (M : RandMech) (hM : Axioms M) (N : Nat) (hN : N ≥ 3) :
    ∃ P : Prof, 2 ≤ size P ∧ size P ≤ N ∧ EffLeU M N P := by
  refine Classical.byContradiction (fun hnone => ?_)
  have heff : ∀ P : Prof, 2 ≤ size P → size P ≤ N →
      (44 + 124 * (2 ^ (N - 3) : Int)) * W M P > (47 + 112 * (2 ^ (N - 3) : Int)) * opt P * M.D := by
    intro P h1 h2
    have hnot : ¬ EffLeU M N P := fun h => hnone ⟨P, h1, h2, h⟩
    unfold EffLeU at hnot; exact Int.lt_of_not_ge hnot
  let k : Nat := N - 2
  have hk_ge1 : k ≥ 1 := by omega
  have z : ∀ P m v, P m v = 0 → M.X P m v = 0 := fun P m v h => (hM.supp P m v h).1
  have zy : ∀ P a b, P 1 a = 0 ∨ P 2 b = 0 → M.Y P a b = 0 := fun P a b h => hM.ysupp P a b h

  have pAB_facts : ∀ a b : Nat, 1 ≤ a → a ≤ 4 → 1 ≤ b → b ≤ 4 →
      let P := pAB a b k
      let qA := M.X P 1 a - M.Y P a b
      let qB := M.X P 2 b - M.Y P a b
      let qAB := M.Y P a b
      let qG := M.X P 3 4
      qA ≥ 0 ∧ qB ≥ 0 ∧ qG ≥ 0 ∧ qA + qB + qAB + qG ≤ M.D ∧
      W M P = (a : Int) * qA + (b : Int) * qB + ((a + b : Nat) : Int) * qAB + 4 * qG := by
    intro a b ha1 ha4 hb1 hb4
    let P := pAB a b k
    have h1 : ∀ y, y ≠ a → P 1 y = 0 := fun y hy => by
      dsimp only [P, pAB, ind]; simp [hy]
    have h2 : ∀ y, y ≠ b → P 2 y = 0 := fun y hy => by
      dsimp only [P, pAB, ind]; simp [hy]
    have h3 : ∀ y, y ≠ 4 → P 3 y = 0 := fun y hy => by
      dsimp only [P, pAB, ind]; simp [hy]
    have hsumY_a : sumV (M.Y P a) = M.Y P a b :=
      sumV_eq_of_zero b (by omega) (fun y _ hy => zy P a y (Or.inr (h2 y hy)))
    have hsumY_b : sumV (fun x => M.Y P x b) = M.Y P a b :=
      sumV_eq_of_zero a (by omega) (fun x _ hx => zy P x b (Or.inl (h1 x hx)))
    have hsumY_all : sumV (fun x => sumV (M.Y P x)) = M.Y P a b := by
      have hrow : ∀ x, (x = 1 ∨ x = 2 ∨ x = 3 ∨ x = 4) → x ≠ a → sumV (M.Y P x) = 0 := fun x _ hx =>
        sumV_zero (zy P x 1 (Or.inl (h1 x hx))) (zy P x 2 (Or.inl (h1 x hx)))
                  (zy P x 3 (Or.inl (h1 x hx))) (zy P x 4 (Or.inl (h1 x hx)))
      rw [sumV_eq_of_zero a (by omega) hrow, hsumY_a]
    have hsumX1 : sumV (M.X P 1) = M.X P 1 a := sumV_eq_of_zero a (by omega) (fun y _ hy => z P 1 y (h1 y hy))
    have hsumX2 : sumV (M.X P 2) = M.X P 2 b := sumV_eq_of_zero b (by omega) (fun y _ hy => z P 2 y (h2 y hy))
    have hsumX3 : sumV (M.X P 3) = M.X P 3 4 := sumV_eq_of_zero 4 (by omega) (fun y _ hy => z P 3 y (h3 y hy))
    have hqA : M.X P 1 a - M.Y P a b ≥ 0 := by have := hM.yA P a; rw [hsumY_a] at this; omega
    have hqB : M.X P 2 b - M.Y P a b ≥ 0 := by have := hM.yB P b; rw [hsumY_b] at this; omega
    have hqG : M.X P 3 4 ≥ 0 := hM.xnn P 3 4
    have hsim : (M.X P 1 a - M.Y P a b) + (M.X P 2 b - M.Y P a b) + M.Y P a b + M.X P 3 4 ≤ M.D := by
      have hf := hM.feas P; rw [hsumX1, hsumX2, hsumX3, hsumY_all] at hf; omega
    have hW : W M P = (a : Int) * (M.X P 1 a - M.Y P a b) + (b : Int) * (M.X P 2 b - M.Y P a b) +
              ((a + b : Nat) : Int) * M.Y P a b + 4 * M.X P 3 4 := by
      have w1 : sumV (fun y => (y : Int) * M.X P 1 y) = (a : Int) * M.X P 1 a :=
        sumV_eq_of_zero a (by omega) (fun y _ hy => by rw [z P 1 y (h1 y hy)]; omega)
      have w2 : sumV (fun y => (y : Int) * M.X P 2 y) = (b : Int) * M.X P 2 b :=
        sumV_eq_of_zero b (by omega) (fun y _ hy => by rw [z P 2 y (h2 y hy)]; omega)
      have w3 : sumV (fun y => (y : Int) * M.X P 3 y) = 4 * M.X P 3 4 :=
        sumV_eq_of_zero 4 (by omega) (fun y _ hy => by rw [z P 3 y (h3 y hy)]; omega)
      unfold W; rw [w1, w2, w3]
      have hcast : ((a + b : Nat) : Int) = (a : Int) + (b : Int) := Int.natCast_add a b
      rw [hcast, Int.mul_sub, Int.mul_sub, Int.add_mul]; omega
    exact ⟨hqA, hqB, hqG, hsim, hW⟩

  have pAB_size : ∀ a b : Nat, 1 ≤ a → a ≤ 4 → 1 ≤ b → b ≤ 4 → size (pAB a b k) = N := by
    intro a b ha1 ha4 hb1 hb4
    have ha : a = 1 ∨ a = 2 ∨ a = 3 ∨ a = 4 := by omega
    have hb : b = 1 ∨ b = 2 ∨ b = 3 ∨ b = 4 := by omega
    rcases ha with rfl | rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl | rfl <;> (unfold size pAB ind; simp; omega)
  have pAB_opt : ∀ a b : Nat, 1 ≤ a → a ≤ 4 → 1 ≤ b → b ≤ 4 → a + b ≥ 4 → opt (pAB a b k) = ((a + b : Nat) : Int) := by
    intro a b ha1 ha4 hb1 hb4 hab
    have hk_pos : 0 < k := by omega
    have ha : a = 1 ∨ a = 2 ∨ a = 3 ∨ a = 4 := by omega
    have hb : b = 1 ∨ b = 2 ∨ b = 3 ∨ b = 4 := by omega
    rcases ha with rfl | rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl | rfl <;> (unfold opt topV pAB ind; simp [hk_pos]; try omega)

  -- Instantiate the 7 bottom profiles (A:1..3,B:4,AB:4xk), (A:4,B:1..3,AB:4xk), (A:4,B:4,AB:4xk)
  have hA1 := pAB_facts 1 4 (by omega) (by omega) (by omega) (by omega)
  have hA2 := pAB_facts 2 4 (by omega) (by omega) (by omega) (by omega)
  have hA3 := pAB_facts 3 4 (by omega) (by omega) (by omega) (by omega)
  have hB1 := pAB_facts 4 1 (by omega) (by omega) (by omega) (by omega)
  have hB2 := pAB_facts 4 2 (by omega) (by omega) (by omega) (by omega)
  have hB3 := pAB_facts 4 3 (by omega) (by omega) (by omega) (by omega)
  have h44 := pAB_facts 4 4 (by omega) (by omega) (by omega) (by omega)

  let qA1 := M.X (pAB 1 4 k) 1 1 - M.Y (pAB 1 4 k) 1 4; let qB1 := M.X (pAB 1 4 k) 2 4 - M.Y (pAB 1 4 k) 1 4
  let qAB1 := M.Y (pAB 1 4 k) 1 4; let qG1 := M.X (pAB 1 4 k) 3 4; let pA1 := M.Pay (pAB 1 4 k) 1 1
  let qA2 := M.X (pAB 2 4 k) 1 2 - M.Y (pAB 2 4 k) 2 4; let qB2 := M.X (pAB 2 4 k) 2 4 - M.Y (pAB 2 4 k) 2 4
  let qAB2 := M.Y (pAB 2 4 k) 2 4; let qG2 := M.X (pAB 2 4 k) 3 4; let pA2 := M.Pay (pAB 2 4 k) 1 2
  let qA3 := M.X (pAB 3 4 k) 1 3 - M.Y (pAB 3 4 k) 3 4; let qB3 := M.X (pAB 3 4 k) 2 4 - M.Y (pAB 3 4 k) 3 4
  let qAB3 := M.Y (pAB 3 4 k) 3 4; let qG3 := M.X (pAB 3 4 k) 3 4; let pA3 := M.Pay (pAB 3 4 k) 1 3
  let rA1 := M.X (pAB 4 1 k) 1 4 - M.Y (pAB 4 1 k) 4 1; let rB1 := M.X (pAB 4 1 k) 2 1 - M.Y (pAB 4 1 k) 4 1
  let rAB1 := M.Y (pAB 4 1 k) 4 1; let rG1 := M.X (pAB 4 1 k) 3 4; let pB1 := M.Pay (pAB 4 1 k) 2 1
  let rA2 := M.X (pAB 4 2 k) 1 4 - M.Y (pAB 4 2 k) 4 2; let rB2 := M.X (pAB 4 2 k) 2 2 - M.Y (pAB 4 2 k) 4 2
  let rAB2 := M.Y (pAB 4 2 k) 4 2; let rG2 := M.X (pAB 4 2 k) 3 4; let pB2 := M.Pay (pAB 4 2 k) 2 2
  let rA3 := M.X (pAB 4 3 k) 1 4 - M.Y (pAB 4 3 k) 4 3; let rB3 := M.X (pAB 4 3 k) 2 3 - M.Y (pAB 4 3 k) 4 3
  let rAB3 := M.Y (pAB 4 3 k) 4 3; let rG3 := M.X (pAB 4 3 k) 3 4; let pB3 := M.Pay (pAB 4 3 k) 2 3
  let qA4 := M.X (pAB 4 4 k) 1 4 - M.Y (pAB 4 4 k) 4 4; let qB4 := M.X (pAB 4 4 k) 2 4 - M.Y (pAB 4 4 k) 4 4
  let qAB4 := M.Y (pAB 4 4 k) 4 4; let qG4 := M.X (pAB 4 4 k) 3 4
  let pA4 := M.Pay (pAB 4 4 k) 1 4; let pB4 := M.Pay (pAB 4 4 k) 2 4

  have heffA1 : (44 + 124 * (2 ^ (N - 3) : Int)) * (1 * qA1 + 4 * qB1 + 5 * qAB1 + 4 * qG1) > (47 + 112 * (2 ^ (N - 3) : Int)) * 5 * M.D := by
    have hs := pAB_size 1 4 (by omega) (by omega) (by omega) (by omega)
    have ho := pAB_opt 1 4 (by omega) (by omega) (by omega) (by omega) (by omega)
    have h := heff (pAB 1 4 k) (by omega) (by omega); rw [hA1.2.2.2.2, ho] at h; exact h
  have heffA2 : (44 + 124 * (2 ^ (N - 3) : Int)) * (2 * qA2 + 4 * qB2 + 6 * qAB2 + 4 * qG2) > (47 + 112 * (2 ^ (N - 3) : Int)) * 6 * M.D := by
    have hs := pAB_size 2 4 (by omega) (by omega) (by omega) (by omega)
    have ho := pAB_opt 2 4 (by omega) (by omega) (by omega) (by omega) (by omega)
    have h := heff (pAB 2 4 k) (by omega) (by omega); rw [hA2.2.2.2.2, ho] at h; exact h
  have heffA3 : (44 + 124 * (2 ^ (N - 3) : Int)) * (3 * qA3 + 4 * qB3 + 7 * qAB3 + 4 * qG3) > (47 + 112 * (2 ^ (N - 3) : Int)) * 7 * M.D := by
    have hs := pAB_size 3 4 (by omega) (by omega) (by omega) (by omega)
    have ho := pAB_opt 3 4 (by omega) (by omega) (by omega) (by omega) (by omega)
    have h := heff (pAB 3 4 k) (by omega) (by omega); rw [hA3.2.2.2.2, ho] at h; exact h
  have heffB1 : (44 + 124 * (2 ^ (N - 3) : Int)) * (4 * rA1 + 1 * rB1 + 5 * rAB1 + 4 * rG1) > (47 + 112 * (2 ^ (N - 3) : Int)) * 5 * M.D := by
    have hs := pAB_size 4 1 (by omega) (by omega) (by omega) (by omega)
    have ho := pAB_opt 4 1 (by omega) (by omega) (by omega) (by omega) (by omega)
    have h := heff (pAB 4 1 k) (by omega) (by omega); rw [hB1.2.2.2.2, ho] at h; exact h
  have heffB2 : (44 + 124 * (2 ^ (N - 3) : Int)) * (4 * rA2 + 2 * rB2 + 6 * rAB2 + 4 * rG2) > (47 + 112 * (2 ^ (N - 3) : Int)) * 6 * M.D := by
    have hs := pAB_size 4 2 (by omega) (by omega) (by omega) (by omega)
    have ho := pAB_opt 4 2 (by omega) (by omega) (by omega) (by omega) (by omega)
    have h := heff (pAB 4 2 k) (by omega) (by omega); rw [hB2.2.2.2.2, ho] at h; exact h
  have heffB3 : (44 + 124 * (2 ^ (N - 3) : Int)) * (4 * rA3 + 3 * rB3 + 7 * rAB3 + 4 * rG3) > (47 + 112 * (2 ^ (N - 3) : Int)) * 7 * M.D := by
    have hs := pAB_size 4 3 (by omega) (by omega) (by omega) (by omega)
    have ho := pAB_opt 4 3 (by omega) (by omega) (by omega) (by omega) (by omega)
    have h := heff (pAB 4 3 k) (by omega) (by omega); rw [hB3.2.2.2.2, ho] at h; exact h

  have hirA1 : pA1 ≤ 1 * (qA1 + qAB1) := by have h := hM.ir (pAB 1 4 k) 1 1; dsimp only [pA1, qA1, qAB1]; omega
  have hirB1 : pB1 ≤ 1 * (rB1 + rAB1) := by have h := hM.ir (pAB 4 1 k) 2 1; dsimp only [pB1, rB1, rAB1]; omega

  -- Top profiles S_v = (A:v, AB:4) for v = 1, 2, 3
  have pS_facts : ∀ v : Nat, 1 ≤ v → v ≤ 3 →
      M.X (pS v) 1 v + M.X (pS v) 3 4 ≤ M.D ∧
      (44 + 124 * (2 ^ (N - 3) : Int)) * ((v : Int) * M.X (pS v) 1 v + 4 * M.X (pS v) 3 4) >
        (47 + 112 * (2 ^ (N - 3) : Int)) * 4 * M.D := by
    intro v hv1 hv3
    have h1 : ∀ y, y ≠ v → pS v 1 y = 0 := fun y hy => by unfold pS ind; simp [hy]
    have h2 : ∀ y, pS v 2 y = 0 := fun y => by unfold pS ind; simp
    have h3 : ∀ y, y ≠ 4 → pS v 3 y = 0 := fun y hy => by unfold pS ind; simp [hy]
    have hX1 : sumV (M.X (pS v) 1) = M.X (pS v) 1 v := sumV_eq_of_zero v (by omega) (fun y _ hy => z _ 1 y (h1 y hy))
    have hX2 : sumV (M.X (pS v) 2) = 0 := sumV_zero (z _ 2 1 (h2 1)) (z _ 2 2 (h2 2)) (z _ 2 3 (h2 3)) (z _ 2 4 (h2 4))
    have hX3 : sumV (M.X (pS v) 3) = M.X (pS v) 3 4 := sumV_eq_of_zero 4 (by omega) (fun y _ hy => z _ 3 y (h3 y hy))
    have hY : sumV (fun x => sumV (M.Y (pS v) x)) = 0 := by
      have hr : ∀ x, sumV (M.Y (pS v) x) = 0 := fun x =>
        sumV_zero (zy _ x 1 (Or.inr (h2 1))) (zy _ x 2 (Or.inr (h2 2))) (zy _ x 3 (Or.inr (h2 3))) (zy _ x 4 (Or.inr (h2 4)))
      exact sumV_zero (hr 1) (hr 2) (hr 3) (hr 4)
    have hsim : M.X (pS v) 1 v + M.X (pS v) 3 4 ≤ M.D := by have hf := hM.feas (pS v); rw [hX1, hX2, hX3, hY] at hf; omega
    have hv_c : v = 1 ∨ v = 2 ∨ v = 3 := by omega
    have hsz : size (pS v) = 2 := by rcases hv_c with rfl | rfl | rfl <;> decide
    have ho : opt (pS v) = 4 := by rcases hv_c with rfl | rfl | rfl <;> decide
    have hW : W M (pS v) = (v : Int) * M.X (pS v) 1 v + 4 * M.X (pS v) 3 4 := by
      have w1 : sumV (fun y => (y : Int) * M.X (pS v) 1 y) = (v : Int) * M.X (pS v) 1 v :=
        sumV_eq_of_zero v (by omega) (fun y _ hy => by rw [z _ 1 y (h1 y hy)]; omega)
      have w2 : sumV (fun y => (y : Int) * M.X (pS v) 2 y) = 0 :=
        sumV_zero (by rw [z _ 2 1 (h2 1)]; omega) (by rw [z _ 2 2 (h2 2)]; omega)
                  (by rw [z _ 2 3 (h2 3)]; omega) (by rw [z _ 2 4 (h2 4)]; omega)
      have w3 : sumV (fun y => (y : Int) * M.X (pS v) 3 y) = 4 * M.X (pS v) 3 4 :=
        sumV_eq_of_zero 4 (by omega) (fun y _ hy => by rw [z _ 3 y (h3 y hy)]; omega)
      unfold W; rw [w1, w2, w3]; omega
    have he := heff (pS v) (by omega) (by omega)
    rw [hW, ho] at he
    exact ⟨hsim, he⟩

  have hS1 := pS_facts 1 (by omega) (by omega)
  have hS2 := pS_facts 2 (by omega) (by omega)
  have hS3 := pS_facts 3 (by omega) (by omega)
  let s1 := M.X (pS 1) 1 1; let g1 := M.X (pS 1) 3 4; let ps1 := M.Pay (pS 1) 1 1
  let s2 := M.X (pS 2) 1 2; let g2 := M.X (pS 2) 3 4; let ps2 := M.Pay (pS 2) 1 2
  let s3 := M.X (pS 3) 1 3; let g3 := M.X (pS 3) 3 4; let ps3 := M.Pay (pS 3) 1 3

  -- Pure-AB chain pCh 0 .. pCh (N-3)
  let qG_ch2 := M.X (pCh 0) 3 4; let PG2 := M.Pay (pCh 0) 3 4
  have hsim_ch2 : qG_ch2 ≤ M.D := by
    have hf := hM.feas (pCh 0)
    have h1 : ∀ y, pCh 0 1 y = 0 := fun y => by unfold pCh ind; simp
    have h2 : ∀ y, pCh 0 2 y = 0 := fun y => by unfold pCh ind; simp
    have h3 : ∀ y, y ≠ 4 → pCh 0 3 y = 0 := fun y hy => by unfold pCh ind; simp [hy]
    have hX1 : sumV (M.X (pCh 0) 1) = 0 := sumV_zero (z _ 1 1 (h1 1)) (z _ 1 2 (h1 2)) (z _ 1 3 (h1 3)) (z _ 1 4 (h1 4))
    have hX2 : sumV (M.X (pCh 0) 2) = 0 := sumV_zero (z _ 2 1 (h2 1)) (z _ 2 2 (h2 2)) (z _ 2 3 (h2 3)) (z _ 2 4 (h2 4))
    have hX3 : sumV (M.X (pCh 0) 3) = qG_ch2 := sumV_eq_of_zero 4 (by omega) (fun y _ hy => z _ 3 y (h3 y hy))
    have hY : sumV (fun x => sumV (M.Y (pCh 0) x)) = 0 := by
      have hr : ∀ x, sumV (M.Y (pCh 0) x) = 0 := fun x =>
        sumV_zero (zy _ x 1 (Or.inl (h1 x))) (zy _ x 2 (Or.inl (h1 x))) (zy _ x 3 (Or.inl (h1 x))) (zy _ x 4 (Or.inl (h1 x)))
      exact sumV_zero (hr 1) (hr 2) (hr 3) (hr 4)
    rw [hX1, hX2, hX3, hY] at hf; omega

  let sFn : Nat → Int := fun j => U M (pCh j) 3 4
  have hch_step : ∀ j : Nat, j < N - 3 → ((j : Int) + 3) * sFn j ≥ 2 * ((j : Int) + 2) * sFn (j + 1) := by
    intro j _
    have hdev : IsDev2 (pCh j) 3 4 3 4 3 4 (pCh (j + 1)) := by
      intro x y; unfold pCh ind
      by_cases h : x = 3 ∧ y = 4
      · rcases h with ⟨rfl, rfl⟩; simp
      · simp [h]
    have hf := hM.fnpSame (pCh j) (pCh (j + 1)) 3 4 3 4 (by unfold grid; omega) (by unfold grid; omega)
      (by unfold pCh ind; simp) hdev
    have h1 : pCh j 3 4 = j + 2 := by unfold pCh ind; simp
    have h2 : pCh (j + 1) 3 4 = j + 3 := by unfold pCh ind; simp
    have h3 : covv 3 3 4 = 4 := by decide
    rw [h1, h2, h3] at hf
    dsimp only [sFn, U] at hf ⊢
    have hmul : 2 * 4 * M.X (pCh (j + 1)) 3 4 - 2 * M.Pay (pCh (j + 1)) 3 4 =
                2 * (4 * M.X (pCh (j + 1)) 3 4 - M.Pay (pCh (j + 1)) 3 4) := by omega
    rw [hmul] at hf
    have hre : ((j + 2 : Nat) : Int) * (2 * (4 * M.X (pCh (j + 1)) 3 4 - M.Pay (pCh (j + 1)) 3 4)) =
               2 * ((j : Int) + 2) * (4 * M.X (pCh (j + 1)) 3 4 - M.Pay (pCh (j + 1)) 3 4) := by
      have hc : ((j + 2 : Nat) : Int) = (j : Int) + 2 := by omega
      rw [hc, ← Int.mul_assoc, Int.mul_comm ((j : Int) + 2) 2]
    have hc3 : ((j + 3 : Nat) : Int) = (j : Int) + 3 := by omega
    rw [hre, hc3] at hf; exact hf

  have hagg := chain_agg sFn (N - 3) hch_step
  have hend_step : sFn (N - 3) ≥ (((N - 3 : Nat) : Int) + 2) * (4 * qAB4 - pA4 - pB4) := by
    have hdev : IsDev2 (pCh (N - 3)) 3 4 1 4 2 4 (pAB 4 4 k) := by
      intro x y; unfold pCh pAB ind
      by_cases h1 : x = 1 ∧ y = 4
      · rcases h1 with ⟨rfl, rfl⟩; simp
      · by_cases h2 : x = 2 ∧ y = 4
        · rcases h2 with ⟨rfl, rfl⟩; simp
        · by_cases h3 : x = 3 ∧ y = 4
          · rcases h3 with ⟨rfl, rfl⟩; simp; omega
          · simp [h1, h2, h3]
    have hf := hM.fnpDiff (pCh (N - 3)) (pAB 4 4 k) 3 4 1 4 2 4
      (by unfold grid; omega) (by unfold grid; omega) (by unfold grid; omega)
      (by unfold pCh ind; simp) (by decide) hdev
    have hp1 : pAB 4 4 k 1 4 = 1 := by unfold pAB ind; simp
    have hp2 : pAB 4 4 k 2 4 = 1 := by unfold pAB ind; simp
    have hpk : pCh (N - 3) 3 4 = (N - 3) + 2 := by unfold pCh ind; simp
    have hc1 : covv 1 3 4 = 0 := by decide
    have hc2 : covv 2 3 4 = 0 := by decide
    rw [hp1, hp2, hpk, hc1, hc2] at hf
    simp only [Int.ofNat_one, Int.one_mul, Int.mul_zero, Int.zero_mul, Int.zero_add, and_self, ↓reduceIte] at hf
    have hcast : (((N - 3 + 2 : Nat) : Int)) = ((N - 3 : Nat) : Int) + 2 := by omega
    rw [hcast] at hf
    dsimp only [sFn, qAB4, pA4, pB4]
    have h4 : ((4 : Nat) : Int) = 4 := rfl
    have hsub : 4 * M.Y (pAB 4 4 k) 4 4 - (M.Pay (pAB 4 4 k) 1 4 + M.Pay (pAB 4 4 k) 2 4) =
                4 * M.Y (pAB 4 4 k) 4 4 - M.Pay (pAB 4 4 k) 1 4 - M.Pay (pAB 4 4 k) 2 4 := by omega
    rw [h4, hsub] at hf; exact hf

  have hch_bound : 4 * qG_ch2 - PG2 ≥ 2 * (2 ^ (N - 3) : Int) * (4 * qAB4 - pA4 - pB4) := by
    have hp := pow2_pos (N - 3 + 1)
    have h1 := Int.mul_le_mul_of_nonneg_left hend_step (Int.le_of_lt hp)
    have h2 : ((N - 3 : Nat) : Int) + 2 > 0 := by omega
    have hcomb := Int.le_trans h1 hagg
    have hpow : (2 ^ (N - 3 + 1) : Int) = 2 * (2 ^ (N - 3) : Int) := by rw [Int.pow_succ, Int.mul_comm]
    have heq : (2 ^ (N - 3 + 1) : Int) * ((((N - 3 : Nat) : Int) + 2) * (4 * qAB4 - pA4 - pB4)) =
               (((N - 3 : Nat) : Int) + 2) * (2 * (2 ^ (N - 3) : Int) * (4 * qAB4 - pA4 - pB4)) := by
      rw [hpow, ← Int.mul_assoc, Int.mul_comm (2 * (2 ^ (N - 3) : Int)), Int.mul_assoc]
    rw [heq] at hcomb
    exact Int.le_of_mul_le_mul_left hcomb h2

  -- 9 DSIC inequalities
  have mk_dsic_A : ∀ v1 v2 : Nat, 1 ≤ v1 → v1 ≤ 4 → 1 ≤ v2 → v2 ≤ 4 → v1 ≠ v2 →
      (v2 : Int) * M.X (pAB v2 4 k) 1 v2 - M.Pay (pAB v2 4 k) 1 v2 ≥
      (v2 : Int) * M.X (pAB v1 4 k) 1 v1 - M.Pay (pAB v1 4 k) 1 v1 := by
    intro v1 v2 h1a h1b h2a h2b hne
    have hdev : IsDev1 (pAB v2 4 k) 1 v2 1 v1 (pAB v1 4 k) := by
      intro x y; unfold pAB ind
      by_cases c1 : x = 1 ∧ y = v2
      · rcases c1 with ⟨rfl, rfl⟩; simp [Ne.symm hne]
      · by_cases c2 : x = 1 ∧ y = v1
        · rcases c2 with ⟨rfl, rfl⟩; simp [hne]
        · simp [c1, c2]
    have hd := hM.dsic (pAB v2 4 k) (pAB v1 4 k) 1 v2 1 v1 (by unfold grid; omega) (by unfold grid; omega)
      (by unfold pAB ind; simp) hdev
    have hp1 : pAB v2 4 k 1 v2 = 1 := by unfold pAB ind; simp
    have hp2 : pAB v1 4 k 1 v1 = 1 := by unfold pAB ind; simp
    have hc : covv 1 1 v2 = (v2 : Int) := by unfold covv; simp
    rw [hp1, hp2, hc] at hd; unfold U at hd; omega

  have mk_dsic_B : ∀ v1 v2 : Nat, 1 ≤ v1 → v1 ≤ 4 → 1 ≤ v2 → v2 ≤ 4 → v1 ≠ v2 →
      (v2 : Int) * M.X (pAB 4 v2 k) 2 v2 - M.Pay (pAB 4 v2 k) 2 v2 ≥
      (v2 : Int) * M.X (pAB 4 v1 k) 2 v1 - M.Pay (pAB 4 v1 k) 2 v1 := by
    intro v1 v2 h1a h1b h2a h2b hne
    have hdev : IsDev1 (pAB 4 v2 k) 2 v2 2 v1 (pAB 4 v1 k) := by
      intro x y; unfold pAB ind
      by_cases c1 : x = 2 ∧ y = v2
      · rcases c1 with ⟨rfl, rfl⟩; simp [Ne.symm hne]
      · by_cases c2 : x = 2 ∧ y = v1
        · rcases c2 with ⟨rfl, rfl⟩; simp [hne]
        · simp [c1, c2]
    have hd := hM.dsic (pAB 4 v2 k) (pAB 4 v1 k) 2 v2 2 v1 (by unfold grid; omega) (by unfold grid; omega)
      (by unfold pAB ind; simp) hdev
    have hp1 : pAB 4 v2 k 2 v2 = 1 := by unfold pAB ind; simp
    have hp2 : pAB 4 v1 k 2 v1 = 1 := by unfold pAB ind; simp
    have hc : covv 2 2 v2 = (v2 : Int) := by unfold covv; simp
    rw [hp1, hp2, hc] at hd; unfold U at hd; omega

  have hdsic_A21 : 2 * (qA2 + qAB2) - pA2 ≥ 2 * (qA1 + qAB1) - pA1 := by
    have h := mk_dsic_A 1 2 (by omega) (by omega) (by omega) (by omega) (by omega)
    dsimp only [qA2, qAB2, pA2, qA1, qAB1, pA1]; omega
  have hdsic_A32 : 3 * (qA3 + qAB3) - pA3 ≥ 3 * (qA2 + qAB2) - pA2 := by
    have h := mk_dsic_A 2 3 (by omega) (by omega) (by omega) (by omega) (by omega)
    dsimp only [qA3, qAB3, pA3, qA2, qAB2, pA2]; omega
  have hdsic_A43 : 4 * (qA4 + qAB4) - pA4 ≥ 4 * (qA3 + qAB3) - pA3 := by
    have h := mk_dsic_A 3 4 (by omega) (by omega) (by omega) (by omega) (by omega)
    dsimp only [qA4, qAB4, pA4, qA3, qAB3, pA3]; omega
  have hdsic_B21 : 2 * (rB2 + rAB2) - pB2 ≥ 2 * (rB1 + rAB1) - pB1 := by
    have h := mk_dsic_B 1 2 (by omega) (by omega) (by omega) (by omega) (by omega)
    dsimp only [rB2, rAB2, pB2, rB1, rAB1, pB1]; omega
  have hdsic_B32 : 3 * (rB3 + rAB3) - pB3 ≥ 3 * (rB2 + rAB2) - pB2 := by
    have h := mk_dsic_B 2 3 (by omega) (by omega) (by omega) (by omega) (by omega)
    dsimp only [rB3, rAB3, pB3, rB2, rAB2, pB2]; omega
  have hdsic_B43 : 4 * (qB4 + qAB4) - pB4 ≥ 4 * (rB3 + rAB3) - pB3 := by
    have h := mk_dsic_B 3 4 (by omega) (by omega) (by omega) (by omega) (by omega)
    dsimp only [qB4, qAB4, pB4, rB3, rAB3, pB3]; omega

  have hdsic_S12 : 1 * s1 - ps1 ≥ 1 * s2 - ps2 := by
    have hdev : IsDev1 (pS 1) 1 1 1 2 (pS 2) := by
      intro x y; unfold pS ind
      by_cases c1 : x = 1 ∧ y = 1
      · rcases c1 with ⟨rfl, rfl⟩; simp
      · by_cases c2 : x = 1 ∧ y = 2
        · rcases c2 with ⟨rfl, rfl⟩; simp
        · simp [c1, c2]
    have hd := hM.dsic (pS 1) (pS 2) 1 1 1 2 (by unfold grid; omega) (by unfold grid; omega) (by decide) hdev
    have h1 : pS 1 1 1 = 1 := by decide
    have h2 : pS 2 1 2 = 1 := by decide
    have h3 : covv 1 1 1 = 1 := by decide
    rw [h1, h2, h3] at hd; dsimp only [U, s1, ps1, s2, ps2] at hd ⊢; omega

  have hdsic_S23 : 2 * s2 - ps2 ≥ 2 * s3 - ps3 := by
    have hdev : IsDev1 (pS 2) 1 2 1 3 (pS 3) := by
      intro x y; unfold pS ind
      by_cases c1 : x = 1 ∧ y = 2
      · rcases c1 with ⟨rfl, rfl⟩; simp
      · by_cases c2 : x = 1 ∧ y = 3
        · rcases c2 with ⟨rfl, rfl⟩; simp
        · simp [c1, c2]
    have hd := hM.dsic (pS 2) (pS 3) 1 2 1 3 (by unfold grid; omega) (by unfold grid; omega) (by decide) hdev
    have h1 : pS 2 1 2 = 1 := by decide
    have h2 : pS 3 1 3 = 1 := by decide
    have h3 : covv 1 1 2 = 2 := by decide
    rw [h1, h2, h3] at hd; dsimp only [U, s2, ps2, s3, ps3] at hd ⊢; omega

  have hdsic_S3c : 2 * (3 * s3 - ps3) ≥ 3 * qG_ch2 - PG2 := by
    have hdev : IsDev1 (pS 3) 1 3 3 4 (pCh 0) := by
      intro x y; unfold pS pCh ind
      by_cases c1 : x = 1 ∧ y = 3
      · rcases c1 with ⟨rfl, rfl⟩; simp
      · by_cases c2 : x = 3 ∧ y = 4
        · rcases c2 with ⟨rfl, rfl⟩; simp
        · simp [c1, c2]
    have hd := hM.dsic (pS 3) (pCh 0) 1 3 3 4 (by unfold grid; omega) (by unfold grid; omega) (by decide) hdev
    have h1 : pS 3 1 3 = 1 := by decide
    have h2 : pCh 0 3 4 = 2 := by decide
    have h3 : covv 3 1 3 = 3 := by decide
    rw [h1, h2, h3] at hd; dsimp only [U, s3, ps3, qG_ch2, PG2] at hd ⊢; omega

  exact farkas_core_V4 N M.D
    qA1 qB1 qAB1 qG1 pA1 hA1.1 hA1.2.2.2.1 heffA1 hirA1
    qA2 qB2 qAB2 qG2 pA2 hA2.1 hA2.2.2.2.1 heffA2
    qA3 qB3 qAB3 qG3 pA3 hA3.1 hA3.2.2.2.1 heffA3
    rA1 rB1 rAB1 rG1 pB1 hB1.2.1 hB1.2.2.2.1 heffB1 hirB1
    rA2 rB2 rAB2 rG2 pB2 hB2.2.1 hB2.2.2.2.1 heffB2
    rA3 rB3 rAB3 rG3 pB3 hB3.2.1 hB3.2.2.2.1 heffB3
    qA4 qB4 qAB4 qG4 pA4 pB4 h44.2.2.1 h44.2.2.2.1
    s1 g1 ps1 s2 g2 ps2 s3 g3 ps3 (hM.npt _ _ _)
    hS1.1 hS1.2 hS2.1 hS2.2 hS3.1 hS3.2
    qG_ch2 PG2 hsim_ch2 hch_bound
    hdsic_A21 hdsic_A32 hdsic_A43 hdsic_B21 hdsic_B32 hdsic_B43
    hdsic_S12 hdsic_S23 hdsic_S3c

/-- Epsilon-delta asymptotic upper bound over the shared `RandMech` / `Axioms` class:
    for EVERY rational eps = epsNum/epsDen > 0, there exists N >= 3 such that EVERY mechanism
    satisfying `Axioms M` has a profile of size <= N with eff(M, P) <= 28/31 + epsNum/epsDen. -/
theorem ub_limit (epsNum epsDen : Int) (heNum : epsNum > 0) (heDen : epsDen > 0) :
    ∃ N : Nat, N ≥ 3 ∧ ∀ M : RandMech, Axioms M →
      ∃ P : Prof, 2 ≤ size P ∧ size P ≤ N ∧
        (31 * epsDen) * W M P ≤ (28 * epsDen + 31 * epsNum) * opt P * M.D := by
  let N := 3 + epsDen.toNat
  refine ⟨N, by omega, fun M hM => ?_⟩
  rcases ub_half M hM N (by omega) with ⟨P, h1, h2, hU⟩
  refine ⟨P, h1, h2, ?_⟩
  unfold EffLeU at hU
  let t : Int := (2 ^ (N - 3) : Int)
  have ht_ge : t ≥ epsDen + 1 := by
    have hnat : 2 ^ (N - 3) ≥ (N - 3) + 1 := pow2_ge_succ (N - 3)
    have hcast : ((2 ^ (N - 3) : Nat) : Int) = t := by dsimp only [t]; exact Int.natCast_pow 2 (N - 3)
    omega
  have ht_pos : t > 0 := by omega
  have hrDen_pos : (44 + 124 * t : Int) > 0 := by omega
  have hopt_nn : opt P ≥ 0 := by unfold opt; split <;> omega
  have hOD_nn : opt P * M.D ≥ 0 := Int.mul_nonneg hopt_nn (Int.le_of_lt hM.hD)
  -- (31 * epsDen) * (47 + 112*t) - (44 + 124*t) * (28 * epsDen) = 225 * epsDen
  -- and (44 + 124*t) * (31 * epsNum) >= (44 + 124*t) * 31 >= 124 * 31 * epsDen = 3844 * epsDen > 225 * epsDen!
  have hfrac : (31 * epsDen) * (47 + 112 * t) ≤ (44 + 124 * t) * (28 * epsDen + 31 * epsNum) := by
    have hmul : (44 + 124 * t) * (31 * epsNum) ≥ (44 + 124 * t) * 31 := by
      have : 31 * epsNum ≥ 31 := by omega
      exact Int.mul_le_mul_of_nonneg_left this (by omega)
    have hlin : (31 * epsDen) * (47 + 112 * t) - (44 + 124 * t) * (28 * epsDen) = 225 * epsDen := by
      have h1 : (31 * epsDen) * (47 + 112 * t) = 1457 * epsDen + 3472 * (epsDen * t) := by
        rw [Int.mul_add]
        have a : (31 * epsDen) * 47 = 1457 * epsDen := by rw [Int.mul_comm (31 * epsDen) 47, ← Int.mul_assoc]; rfl
        have b : (31 * epsDen) * (112 * t) = 3472 * (epsDen * t) := by
          rw [← Int.mul_assoc, Int.mul_assoc 31 epsDen 112, Int.mul_comm epsDen 112, ← Int.mul_assoc 31 112 epsDen, Int.mul_assoc]
          rfl
        rw [a, b]
      have h2 : (44 + 124 * t) * (28 * epsDen) = 1232 * epsDen + 3472 * (epsDen * t) := by
        rw [Int.add_mul]
        have a : 44 * (28 * epsDen) = 1232 * epsDen := by rw [← Int.mul_assoc]; rfl
        have b : (124 * t) * (28 * epsDen) = 3472 * (epsDen * t) := by
          rw [Int.mul_comm (124 * t), ← Int.mul_assoc, Int.mul_assoc 28 epsDen 124, Int.mul_comm epsDen 124, ← Int.mul_assoc 28 124 epsDen, Int.mul_assoc]
          rfl
        rw [a, b]
      omega
    have h2 : (44 + 124 * t) * (28 * epsDen + 31 * epsNum) =
              (44 + 124 * t) * (28 * epsDen) + (44 + 124 * t) * (31 * epsNum) := Int.mul_add _ _ _
    omega
  have h1s := Int.mul_le_mul_of_nonneg_left hU (by omega : (0 : Int) ≤ 31 * epsDen)
  have h2s := Int.mul_le_mul_of_nonneg_right hfrac hOD_nn
  have heqL : (31 * epsDen) * ((44 + 124 * t) * W M P) = (44 + 124 * t) * ((31 * epsDen) * W M P) := by
    simp only [Int.mul_assoc, Int.mul_comm, Int.mul_left_comm]
  have heqM : (31 * epsDen) * ((47 + 112 * t) * opt P * M.D) =
              ((31 * epsDen) * (47 + 112 * t)) * (opt P * M.D) := by simp only [Int.mul_assoc]
  have heqR : ((44 + 124 * t) * (28 * epsDen + 31 * epsNum)) * (opt P * M.D) =
              (44 + 124 * t) * ((28 * epsDen + 31 * epsNum) * opt P * M.D) := by simp only [Int.mul_assoc]
  rw [heqL, heqM] at h1s; rw [heqR] at h2s
  exact Int.le_of_mul_le_mul_left (Int.le_trans h1s h2s) hrDen_pos


-- ============================================================================
-- 2. EXACT D = 62 (2 * 31) 125-STATE MECHANISM TABLES (SHA 2e7351130a645ed9...)
-- ============================================================================

def D : Int := 62

def qa_i (a b g : Nat) : Int :=
  match a, b, g with
  | 1, 0, 0 => 58
  | 1, 0, 1 => 58
  | 1, 0, 2 => 4
  | 1, 0, 3 => 4
  | 1, 0, 4 => 4
  | 1, 1, 0 => 3
  | 1, 1, 1 => 6
  | 1, 1, 2 => 4
  | 1, 1, 3 => 4
  | 1, 1, 4 => 4
  | 1, 2, 0 => 3
  | 1, 2, 2 => 4
  | 1, 2, 3 => 3
  | 1, 3, 0 => 2
  | 1, 3, 2 => 1
  | 2, 0, 0 => 58
  | 2, 0, 1 => 58
  | 2, 0, 2 => 56
  | 2, 0, 3 => 14
  | 2, 0, 4 => 12
  | 2, 1, 0 => 7
  | 2, 1, 1 => 7
  | 2, 1, 2 => 10
  | 2, 1, 3 => 11
  | 2, 1, 4 => 9
  | 2, 2, 0 => 6
  | 2, 2, 1 => 6
  | 2, 2, 2 => 6
  | 2, 2, 3 => 6
  | 2, 2, 4 => 6
  | 2, 3, 0 => 4
  | 2, 3, 2 => 6
  | 2, 3, 3 => 4
  | 2, 3, 4 => 5
  | 2, 4, 0 => 4
  | 2, 4, 2 => 4
  | 2, 4, 3 => 4
  | 3, 0, 0 => 58
  | 3, 0, 1 => 58
  | 3, 0, 2 => 56
  | 3, 0, 3 => 23
  | 3, 0, 4 => 22
  | 3, 1, 0 => 7
  | 3, 1, 1 => 6
  | 3, 1, 2 => 10
  | 3, 1, 3 => 11
  | 3, 1, 4 => 14
  | 3, 2, 0 => 5
  | 3, 2, 2 => 6
  | 3, 2, 3 => 8
  | 3, 2, 4 => 5
  | 3, 3, 0 => 4
  | 3, 3, 2 => 6
  | 3, 3, 3 => 6
  | 3, 3, 4 => 6
  | 3, 4, 0 => 4
  | 3, 4, 2 => 6
  | 3, 4, 3 => 6
  | 4, 0, 0 => 58
  | 4, 0, 1 => 58
  | 4, 0, 2 => 56
  | 4, 0, 3 => 56
  | 4, 0, 4 => 23
  | 4, 1, 0 => 6
  | 4, 1, 1 => 17
  | 4, 1, 2 => 25
  | 4, 1, 3 => 25
  | 4, 1, 4 => 10
  | 4, 2, 0 => 6
  | 4, 2, 1 => 2
  | 4, 2, 2 => 9
  | 4, 2, 3 => 9
  | 4, 2, 4 => 14
  | 4, 3, 0 => 4
  | 4, 3, 2 => 6
  | 4, 3, 3 => 6
  | 4, 3, 4 => 14
  | 4, 4, 0 => 4
  | 4, 4, 1 => 6
  | 4, 4, 2 => 6
  | 4, 4, 3 => 6
  | 4, 4, 4 => 6
  | _, _, _ => 0

def qb_i (a b g : Nat) : Int :=
  match a, b, g with
  | 0, 1, 0 => 58
  | 0, 1, 1 => 58
  | 0, 1, 2 => 4
  | 0, 1, 3 => 4
  | 0, 1, 4 => 4
  | 0, 2, 0 => 58
  | 0, 2, 1 => 58
  | 0, 2, 2 => 56
  | 0, 2, 3 => 14
  | 0, 2, 4 => 12
  | 0, 3, 0 => 58
  | 0, 3, 1 => 58
  | 0, 3, 2 => 56
  | 0, 3, 3 => 23
  | 0, 3, 4 => 22
  | 0, 4, 0 => 58
  | 0, 4, 1 => 58
  | 0, 4, 2 => 56
  | 0, 4, 3 => 56
  | 0, 4, 4 => 23
  | 1, 1, 0 => 3
  | 1, 1, 1 => 6
  | 1, 1, 2 => 4
  | 1, 1, 3 => 4
  | 1, 1, 4 => 4
  | 1, 2, 0 => 7
  | 1, 2, 1 => 7
  | 1, 2, 2 => 10
  | 1, 2, 3 => 11
  | 1, 2, 4 => 9
  | 1, 3, 0 => 7
  | 1, 3, 1 => 6
  | 1, 3, 2 => 10
  | 1, 3, 3 => 11
  | 1, 3, 4 => 14
  | 1, 4, 0 => 6
  | 1, 4, 1 => 17
  | 1, 4, 2 => 25
  | 1, 4, 3 => 25
  | 1, 4, 4 => 10
  | 2, 1, 0 => 3
  | 2, 1, 2 => 4
  | 2, 1, 3 => 3
  | 2, 2, 0 => 6
  | 2, 2, 1 => 6
  | 2, 2, 2 => 6
  | 2, 2, 3 => 6
  | 2, 2, 4 => 6
  | 2, 3, 0 => 5
  | 2, 3, 2 => 6
  | 2, 3, 3 => 8
  | 2, 3, 4 => 5
  | 2, 4, 0 => 6
  | 2, 4, 1 => 2
  | 2, 4, 2 => 9
  | 2, 4, 3 => 9
  | 2, 4, 4 => 14
  | 3, 1, 0 => 2
  | 3, 1, 2 => 1
  | 3, 2, 0 => 4
  | 3, 2, 2 => 6
  | 3, 2, 3 => 4
  | 3, 2, 4 => 5
  | 3, 3, 0 => 4
  | 3, 3, 2 => 6
  | 3, 3, 3 => 6
  | 3, 3, 4 => 6
  | 3, 4, 0 => 4
  | 3, 4, 2 => 6
  | 3, 4, 3 => 6
  | 3, 4, 4 => 14
  | 4, 2, 0 => 4
  | 4, 2, 2 => 4
  | 4, 2, 3 => 4
  | 4, 3, 0 => 4
  | 4, 3, 2 => 6
  | 4, 3, 3 => 6
  | 4, 4, 0 => 4
  | 4, 4, 1 => 6
  | 4, 4, 2 => 6
  | 4, 4, 3 => 6
  | 4, 4, 4 => 6
  | _, _, _ => 0

def qab_i (a b g : Nat) : Int :=
  match a, b, g with
  | 1, 1, 0 => 55
  | 1, 1, 1 => 50
  | 1, 1, 2 => 1
  | 1, 1, 3 => 1
  | 1, 2, 0 => 52
  | 1, 2, 1 => 52
  | 1, 2, 2 => 48
  | 1, 2, 3 => 8
  | 1, 2, 4 => 5
  | 1, 3, 0 => 52
  | 1, 3, 1 => 53
  | 1, 3, 2 => 49
  | 1, 3, 3 => 38
  | 1, 3, 4 => 15
  | 1, 4, 0 => 56
  | 1, 4, 1 => 45
  | 1, 4, 2 => 37
  | 1, 4, 3 => 37
  | 1, 4, 4 => 32
  | 2, 1, 0 => 52
  | 2, 1, 1 => 52
  | 2, 1, 2 => 48
  | 2, 1, 3 => 8
  | 2, 1, 4 => 5
  | 2, 2, 0 => 50
  | 2, 2, 1 => 50
  | 2, 2, 2 => 50
  | 2, 2, 3 => 50
  | 2, 2, 4 => 40
  | 2, 3, 0 => 52
  | 2, 3, 1 => 56
  | 2, 3, 2 => 50
  | 2, 3, 3 => 50
  | 2, 3, 4 => 48
  | 2, 4, 0 => 52
  | 2, 4, 1 => 56
  | 2, 4, 2 => 49
  | 2, 4, 3 => 49
  | 2, 4, 4 => 44
  | 3, 1, 0 => 52
  | 3, 1, 1 => 53
  | 3, 1, 2 => 49
  | 3, 1, 3 => 38
  | 3, 1, 4 => 15
  | 3, 2, 0 => 52
  | 3, 2, 1 => 56
  | 3, 2, 2 => 50
  | 3, 2, 3 => 50
  | 3, 2, 4 => 48
  | 3, 3, 0 => 52
  | 3, 3, 1 => 56
  | 3, 3, 2 => 50
  | 3, 3, 3 => 50
  | 3, 3, 4 => 50
  | 3, 4, 0 => 52
  | 3, 4, 1 => 56
  | 3, 4, 2 => 50
  | 3, 4, 3 => 50
  | 3, 4, 4 => 48
  | 4, 1, 0 => 56
  | 4, 1, 1 => 45
  | 4, 1, 2 => 37
  | 4, 1, 3 => 37
  | 4, 1, 4 => 32
  | 4, 2, 0 => 52
  | 4, 2, 1 => 56
  | 4, 2, 2 => 49
  | 4, 2, 3 => 49
  | 4, 2, 4 => 44
  | 4, 3, 0 => 52
  | 4, 3, 1 => 56
  | 4, 3, 2 => 50
  | 4, 3, 3 => 50
  | 4, 3, 4 => 48
  | 4, 4, 0 => 52
  | 4, 4, 1 => 50
  | 4, 4, 2 => 50
  | 4, 4, 3 => 50
  | 4, 4, 4 => 50
  | _, _, _ => 0

def qg_i (a b g : Nat) : Int :=
  match a, b, g with
  | 0, 0, 1 => 56
  | 0, 0, 2 => 56
  | 0, 0, 3 => 56
  | 0, 0, 4 => 56
  | 0, 1, 2 => 54
  | 0, 1, 3 => 55
  | 0, 1, 4 => 55
  | 0, 2, 3 => 47
  | 0, 2, 4 => 50
  | 0, 3, 3 => 33
  | 0, 3, 4 => 40
  | 0, 4, 4 => 33
  | 1, 0, 2 => 54
  | 1, 0, 3 => 55
  | 1, 0, 4 => 55
  | 1, 1, 2 => 52
  | 1, 1, 3 => 53
  | 1, 1, 4 => 54
  | 1, 2, 3 => 40
  | 1, 2, 4 => 48
  | 1, 3, 3 => 13
  | 1, 3, 4 => 31
  | 1, 4, 4 => 20
  | 2, 0, 3 => 47
  | 2, 0, 4 => 50
  | 2, 1, 3 => 40
  | 2, 1, 4 => 48
  | 2, 2, 4 => 10
  | 2, 3, 4 => 4
  | 2, 4, 4 => 4
  | 3, 0, 3 => 33
  | 3, 0, 4 => 40
  | 3, 1, 3 => 13
  | 3, 1, 4 => 31
  | 3, 2, 4 => 4
  | 4, 0, 4 => 33
  | 4, 1, 4 => 20
  | 4, 2, 4 => 4
  | _, _, _ => 0

def pa_i (x y z w : Nat) : Int :=
  match x, y, z, w with
  | 1, 0, 1, 1 => 26
  | 1, 0, 1, 2 => 1
  | 1, 0, 1, 3 => 2
  | 1, 0, 2, 0 => 3
  | 1, 0, 2, 1 => 23
  | 1, 0, 2, 2 => 42
  | 1, 0, 2, 3 => 11
  | 1, 0, 2, 4 => 5
  | 1, 0, 3, 0 => 3
  | 1, 0, 3, 1 => 25
  | 1, 0, 3, 2 => 44
  | 1, 0, 3, 3 => 38
  | 1, 0, 3, 4 => 15
  | 1, 0, 4, 0 => 5
  | 1, 0, 4, 1 => 5
  | 1, 0, 4, 2 => 10
  | 1, 0, 4, 3 => 37
  | 1, 0, 4, 4 => 32
  | 1, 1, 0, 0 => 58
  | 1, 1, 0, 1 => 58
  | 1, 1, 0, 2 => 4
  | 1, 1, 0, 3 => 4
  | 1, 1, 0, 4 => 4
  | 1, 1, 1, 0 => 58
  | 1, 1, 1, 1 => 56
  | 1, 1, 1, 2 => 5
  | 1, 1, 1, 3 => 5
  | 1, 1, 1, 4 => 4
  | 1, 1, 2, 0 => 55
  | 1, 1, 2, 1 => 52
  | 1, 1, 2, 2 => 52
  | 1, 1, 2, 3 => 11
  | 1, 1, 2, 4 => 5
  | 1, 1, 3, 0 => 54
  | 1, 1, 3, 1 => 53
  | 1, 1, 3, 2 => 50
  | 1, 1, 3, 3 => 38
  | 1, 1, 3, 4 => 15
  | 1, 1, 4, 0 => 56
  | 1, 1, 4, 1 => 45
  | 1, 1, 4, 2 => 37
  | 1, 1, 4, 3 => 37
  | 1, 1, 4, 4 => 32
  | 1, 2, 0, 0 => 58
  | 1, 2, 0, 1 => 58
  | 1, 2, 0, 2 => 4
  | 1, 2, 0, 3 => 4
  | 1, 2, 0, 4 => 4
  | 1, 2, 1, 0 => 58
  | 1, 2, 1, 1 => 56
  | 1, 2, 1, 2 => 5
  | 1, 2, 1, 3 => 5
  | 1, 2, 1, 4 => 4
  | 1, 2, 2, 0 => 55
  | 1, 2, 2, 1 => 52
  | 1, 2, 2, 2 => 52
  | 1, 2, 2, 3 => 11
  | 1, 2, 2, 4 => 5
  | 1, 2, 3, 0 => 54
  | 1, 2, 3, 1 => 53
  | 1, 2, 3, 2 => 50
  | 1, 2, 3, 3 => 38
  | 1, 2, 3, 4 => 15
  | 1, 2, 4, 0 => 56
  | 1, 2, 4, 1 => 45
  | 1, 2, 4, 2 => 37
  | 1, 2, 4, 3 => 37
  | 1, 2, 4, 4 => 32
  | 1, 3, 0, 0 => 58
  | 1, 3, 0, 1 => 58
  | 1, 3, 0, 2 => 4
  | 1, 3, 0, 3 => 4
  | 1, 3, 0, 4 => 4
  | 1, 3, 1, 0 => 58
  | 1, 3, 1, 1 => 56
  | 1, 3, 1, 2 => 5
  | 1, 3, 1, 3 => 5
  | 1, 3, 1, 4 => 4
  | 1, 3, 2, 0 => 55
  | 1, 3, 2, 1 => 52
  | 1, 3, 2, 2 => 52
  | 1, 3, 2, 3 => 11
  | 1, 3, 2, 4 => 5
  | 1, 3, 3, 0 => 54
  | 1, 3, 3, 1 => 53
  | 1, 3, 3, 2 => 50
  | 1, 3, 3, 3 => 38
  | 1, 3, 3, 4 => 15
  | 1, 3, 4, 0 => 56
  | 1, 3, 4, 1 => 45
  | 1, 3, 4, 2 => 37
  | 1, 3, 4, 3 => 37
  | 1, 3, 4, 4 => 32
  | 1, 4, 0, 0 => 58
  | 1, 4, 0, 1 => 58
  | 1, 4, 0, 2 => 4
  | 1, 4, 0, 3 => 4
  | 1, 4, 0, 4 => 4
  | 1, 4, 1, 0 => 58
  | 1, 4, 1, 1 => 56
  | 1, 4, 1, 2 => 5
  | 1, 4, 1, 3 => 5
  | 1, 4, 1, 4 => 4
  | 1, 4, 2, 0 => 55
  | 1, 4, 2, 1 => 52
  | 1, 4, 2, 2 => 52
  | 1, 4, 2, 3 => 11
  | 1, 4, 2, 4 => 5
  | 1, 4, 3, 0 => 54
  | 1, 4, 3, 1 => 53
  | 1, 4, 3, 2 => 50
  | 1, 4, 3, 3 => 38
  | 1, 4, 3, 4 => 15
  | 1, 4, 4, 0 => 56
  | 1, 4, 4, 1 => 45
  | 1, 4, 4, 2 => 37
  | 1, 4, 4, 3 => 37
  | 1, 4, 4, 4 => 32
  | 2, 0, 0, 2 => 52
  | 2, 0, 0, 3 => 10
  | 2, 0, 0, 4 => 8
  | 2, 0, 1, 0 => 1
  | 2, 0, 1, 1 => 30
  | 2, 0, 1, 2 => 55
  | 2, 0, 1, 3 => 16
  | 2, 0, 1, 4 => 15
  | 2, 0, 2, 0 => 4
  | 2, 0, 2, 1 => 27
  | 2, 0, 2, 2 => 50
  | 2, 0, 2, 3 => 75
  | 2, 0, 2, 4 => 81
  | 2, 0, 3, 0 => 5
  | 2, 0, 3, 1 => 30
  | 2, 0, 3, 2 => 50
  | 2, 0, 3, 3 => 70
  | 2, 0, 3, 4 => 91
  | 2, 0, 4, 0 => 5
  | 2, 0, 4, 1 => 27
  | 2, 0, 4, 2 => 42
  | 2, 0, 4, 3 => 69
  | 2, 0, 4, 4 => 56
  | 2, 1, 0, 0 => 58
  | 2, 1, 0, 1 => 58
  | 2, 1, 0, 2 => 56
  | 2, 1, 0, 3 => 14
  | 2, 1, 0, 4 => 12
  | 2, 1, 1, 0 => 59
  | 2, 1, 1, 1 => 59
  | 2, 1, 1, 2 => 59
  | 2, 1, 1, 3 => 19
  | 2, 1, 1, 4 => 16
  | 2, 1, 2, 0 => 56
  | 2, 1, 2, 1 => 56
  | 2, 1, 2, 2 => 56
  | 2, 1, 2, 3 => 75
  | 2, 1, 2, 4 => 81
  | 2, 1, 3, 0 => 56
  | 2, 1, 3, 1 => 56
  | 2, 1, 3, 2 => 56
  | 2, 1, 3, 3 => 70
  | 2, 1, 3, 4 => 91
  | 2, 1, 4, 0 => 56
  | 2, 1, 4, 1 => 56
  | 2, 1, 4, 2 => 55
  | 2, 1, 4, 3 => 69
  | 2, 1, 4, 4 => 56
  | 2, 2, 0, 0 => 116
  | 2, 2, 0, 1 => 116
  | 2, 2, 0, 2 => 112
  | 2, 2, 0, 3 => 28
  | 2, 2, 0, 4 => 24
  | 2, 2, 1, 0 => 118
  | 2, 2, 1, 1 => 118
  | 2, 2, 1, 2 => 116
  | 2, 2, 1, 3 => 38
  | 2, 2, 1, 4 => 28
  | 2, 2, 2, 0 => 112
  | 2, 2, 2, 1 => 112
  | 2, 2, 2, 2 => 112
  | 2, 2, 2, 3 => 112
  | 2, 2, 2, 4 => 92
  | 2, 2, 3, 0 => 112
  | 2, 2, 3, 1 => 112
  | 2, 2, 3, 2 => 112
  | 2, 2, 3, 3 => 108
  | 2, 2, 3, 4 => 106
  | 2, 2, 4, 0 => 112
  | 2, 2, 4, 1 => 112
  | 2, 2, 4, 2 => 106
  | 2, 2, 4, 3 => 106
  | 2, 2, 4, 4 => 88
  | 2, 3, 0, 0 => 116
  | 2, 3, 0, 1 => 116
  | 2, 3, 0, 2 => 112
  | 2, 3, 0, 3 => 28
  | 2, 3, 0, 4 => 24
  | 2, 3, 1, 0 => 118
  | 2, 3, 1, 1 => 118
  | 2, 3, 1, 2 => 116
  | 2, 3, 1, 3 => 38
  | 2, 3, 1, 4 => 28
  | 2, 3, 2, 0 => 112
  | 2, 3, 2, 1 => 112
  | 2, 3, 2, 2 => 112
  | 2, 3, 2, 3 => 112
  | 2, 3, 2, 4 => 92
  | 2, 3, 3, 0 => 112
  | 2, 3, 3, 1 => 112
  | 2, 3, 3, 2 => 112
  | 2, 3, 3, 3 => 108
  | 2, 3, 3, 4 => 106
  | 2, 3, 4, 0 => 112
  | 2, 3, 4, 1 => 112
  | 2, 3, 4, 2 => 106
  | 2, 3, 4, 3 => 106
  | 2, 3, 4, 4 => 88
  | 2, 4, 0, 0 => 116
  | 2, 4, 0, 1 => 116
  | 2, 4, 0, 2 => 112
  | 2, 4, 0, 3 => 28
  | 2, 4, 0, 4 => 24
  | 2, 4, 1, 0 => 118
  | 2, 4, 1, 1 => 118
  | 2, 4, 1, 2 => 116
  | 2, 4, 1, 3 => 38
  | 2, 4, 1, 4 => 28
  | 2, 4, 2, 0 => 112
  | 2, 4, 2, 1 => 112
  | 2, 4, 2, 2 => 112
  | 2, 4, 2, 3 => 112
  | 2, 4, 2, 4 => 92
  | 2, 4, 3, 0 => 112
  | 2, 4, 3, 1 => 112
  | 2, 4, 3, 2 => 112
  | 2, 4, 3, 3 => 108
  | 2, 4, 3, 4 => 106
  | 2, 4, 4, 0 => 112
  | 2, 4, 4, 1 => 112
  | 2, 4, 4, 2 => 106
  | 2, 4, 4, 3 => 106
  | 2, 4, 4, 4 => 88
  | 3, 0, 0, 2 => 52
  | 3, 0, 0, 3 => 30
  | 3, 0, 0, 4 => 29
  | 3, 0, 1, 0 => 1
  | 3, 0, 1, 1 => 30
  | 3, 0, 1, 2 => 57
  | 3, 0, 1, 3 => 77
  | 3, 0, 1, 4 => 45
  | 3, 0, 2, 0 => 6
  | 3, 0, 2, 1 => 27
  | 3, 0, 2, 2 => 50
  | 3, 0, 2, 3 => 80
  | 3, 0, 2, 4 => 101
  | 3, 0, 3, 0 => 5
  | 3, 0, 3, 1 => 30
  | 3, 0, 3, 2 => 50
  | 3, 0, 3, 3 => 76
  | 3, 0, 3, 4 => 100
  | 3, 0, 4, 0 => 5
  | 3, 0, 4, 1 => 27
  | 3, 0, 4, 2 => 51
  | 3, 0, 4, 3 => 75
  | 3, 0, 4, 4 => 68
  | 3, 1, 0, 0 => 58
  | 3, 1, 0, 1 => 58
  | 3, 1, 0, 2 => 56
  | 3, 1, 0, 3 => 33
  | 3, 1, 0, 4 => 32
  | 3, 1, 1, 0 => 59
  | 3, 1, 1, 1 => 59
  | 3, 1, 1, 2 => 61
  | 3, 1, 1, 3 => 82
  | 3, 1, 1, 4 => 46
  | 3, 1, 2, 0 => 58
  | 3, 1, 2, 1 => 56
  | 3, 1, 2, 2 => 56
  | 3, 1, 2, 3 => 80
  | 3, 1, 2, 4 => 101
  | 3, 1, 3, 0 => 56
  | 3, 1, 3, 1 => 56
  | 3, 1, 3, 2 => 56
  | 3, 1, 3, 3 => 76
  | 3, 1, 3, 4 => 100
  | 3, 1, 4, 0 => 56
  | 3, 1, 4, 1 => 56
  | 3, 1, 4, 2 => 61
  | 3, 1, 4, 3 => 75
  | 3, 1, 4, 4 => 68
  | 3, 2, 0, 0 => 116
  | 3, 2, 0, 1 => 116
  | 3, 2, 0, 2 => 112
  | 3, 2, 0, 3 => 47
  | 3, 2, 0, 4 => 44
  | 3, 2, 1, 0 => 118
  | 3, 2, 1, 1 => 118
  | 3, 2, 1, 2 => 118
  | 3, 2, 1, 3 => 99
  | 3, 2, 1, 4 => 58
  | 3, 2, 2, 0 => 114
  | 3, 2, 2, 1 => 112
  | 3, 2, 2, 2 => 112
  | 3, 2, 2, 3 => 118
  | 3, 2, 2, 4 => 112
  | 3, 2, 3, 0 => 112
  | 3, 2, 3, 1 => 112
  | 3, 2, 3, 2 => 112
  | 3, 2, 3, 3 => 113
  | 3, 2, 3, 4 => 113
  | 3, 2, 4, 0 => 112
  | 3, 2, 4, 1 => 112
  | 3, 2, 4, 2 => 112
  | 3, 2, 4, 3 => 112
  | 3, 2, 4, 4 => 96
  | 3, 3, 0, 0 => 174
  | 3, 3, 0, 1 => 174
  | 3, 3, 0, 2 => 168
  | 3, 3, 0, 3 => 69
  | 3, 3, 0, 4 => 66
  | 3, 3, 1, 0 => 177
  | 3, 3, 1, 1 => 177
  | 3, 3, 1, 2 => 177
  | 3, 3, 1, 3 => 147
  | 3, 3, 1, 4 => 87
  | 3, 3, 2, 0 => 171
  | 3, 3, 2, 1 => 168
  | 3, 3, 2, 2 => 168
  | 3, 3, 2, 3 => 174
  | 3, 3, 2, 4 => 159
  | 3, 3, 3, 0 => 168
  | 3, 3, 3, 1 => 168
  | 3, 3, 3, 2 => 168
  | 3, 3, 3, 3 => 168
  | 3, 3, 3, 4 => 168
  | 3, 3, 4, 0 => 168
  | 3, 3, 4, 1 => 168
  | 3, 3, 4, 2 => 168
  | 3, 3, 4, 3 => 168
  | 3, 3, 4, 4 => 144
  | 3, 4, 0, 0 => 174
  | 3, 4, 0, 1 => 174
  | 3, 4, 0, 2 => 168
  | 3, 4, 0, 3 => 69
  | 3, 4, 0, 4 => 66
  | 3, 4, 1, 0 => 177
  | 3, 4, 1, 1 => 177
  | 3, 4, 1, 2 => 177
  | 3, 4, 1, 3 => 147
  | 3, 4, 1, 4 => 87
  | 3, 4, 2, 0 => 171
  | 3, 4, 2, 1 => 168
  | 3, 4, 2, 2 => 168
  | 3, 4, 2, 3 => 174
  | 3, 4, 2, 4 => 159
  | 3, 4, 3, 0 => 168
  | 3, 4, 3, 1 => 168
  | 3, 4, 3, 2 => 168
  | 3, 4, 3, 3 => 168
  | 3, 4, 3, 4 => 168
  | 3, 4, 4, 0 => 168
  | 3, 4, 4, 1 => 168
  | 3, 4, 4, 2 => 168
  | 3, 4, 4, 3 => 168
  | 3, 4, 4, 4 => 144
  | 4, 0, 0, 2 => 52
  | 4, 0, 0, 3 => 129
  | 4, 0, 0, 4 => 32
  | 4, 0, 1, 0 => 12
  | 4, 0, 1, 1 => 41
  | 4, 0, 1, 2 => 67
  | 4, 0, 1, 3 => 116
  | 4, 0, 1, 4 => 97
  | 4, 0, 2, 0 => 9
  | 4, 0, 2, 1 => 33
  | 4, 0, 2, 2 => 56
  | 4, 0, 2, 3 => 80
  | 4, 0, 2, 4 => 121
  | 4, 0, 3, 0 => 5
  | 4, 0, 3, 1 => 30
  | 4, 0, 3, 2 => 50
  | 4, 0, 3, 3 => 76
  | 4, 0, 3, 4 => 124
  | 4, 0, 4, 0 => 5
  | 4, 0, 4, 1 => 27
  | 4, 0, 4, 2 => 51
  | 4, 0, 4, 3 => 75
  | 4, 0, 4, 4 => 100
  | 4, 1, 0, 0 => 58
  | 4, 1, 0, 1 => 58
  | 4, 1, 0, 2 => 56
  | 4, 1, 0, 3 => 132
  | 4, 1, 0, 4 => 35
  | 4, 1, 1, 0 => 70
  | 4, 1, 1, 1 => 70
  | 4, 1, 1, 2 => 71
  | 4, 1, 1, 3 => 121
  | 4, 1, 1, 4 => 98
  | 4, 1, 2, 0 => 61
  | 4, 1, 2, 1 => 62
  | 4, 1, 2, 2 => 62
  | 4, 1, 2, 3 => 80
  | 4, 1, 2, 4 => 121
  | 4, 1, 3, 0 => 56
  | 4, 1, 3, 1 => 56
  | 4, 1, 3, 2 => 56
  | 4, 1, 3, 3 => 76
  | 4, 1, 3, 4 => 124
  | 4, 1, 4, 0 => 56
  | 4, 1, 4, 1 => 56
  | 4, 1, 4, 2 => 61
  | 4, 1, 4, 3 => 75
  | 4, 1, 4, 4 => 100
  | 4, 2, 0, 0 => 116
  | 4, 2, 0, 1 => 116
  | 4, 2, 0, 2 => 112
  | 4, 2, 0, 3 => 146
  | 4, 2, 0, 4 => 47
  | 4, 2, 1, 0 => 128
  | 4, 2, 1, 1 => 128
  | 4, 2, 1, 2 => 128
  | 4, 2, 1, 3 => 138
  | 4, 2, 1, 4 => 99
  | 4, 2, 2, 0 => 117
  | 4, 2, 2, 1 => 118
  | 4, 2, 2, 2 => 118
  | 4, 2, 2, 3 => 118
  | 4, 2, 2, 4 => 132
  | 4, 2, 3, 0 => 112
  | 4, 2, 3, 1 => 112
  | 4, 2, 3, 2 => 112
  | 4, 2, 3, 3 => 113
  | 4, 2, 3, 4 => 137
  | 4, 2, 4, 0 => 112
  | 4, 2, 4, 1 => 112
  | 4, 2, 4, 2 => 112
  | 4, 2, 4, 3 => 112
  | 4, 2, 4, 4 => 121
  | 4, 3, 0, 0 => 174
  | 4, 3, 0, 1 => 174
  | 4, 3, 0, 2 => 168
  | 4, 3, 0, 3 => 168
  | 4, 3, 0, 4 => 69
  | 4, 3, 1, 0 => 186
  | 4, 3, 1, 1 => 186
  | 4, 3, 1, 2 => 186
  | 4, 3, 1, 3 => 186
  | 4, 3, 1, 4 => 127
  | 4, 3, 2, 0 => 174
  | 4, 3, 2, 1 => 174
  | 4, 3, 2, 2 => 174
  | 4, 3, 2, 3 => 174
  | 4, 3, 2, 4 => 176
  | 4, 3, 3, 0 => 168
  | 4, 3, 3, 1 => 168
  | 4, 3, 3, 2 => 168
  | 4, 3, 3, 3 => 168
  | 4, 3, 3, 4 => 192
  | 4, 3, 4, 0 => 168
  | 4, 3, 4, 1 => 168
  | 4, 3, 4, 2 => 168
  | 4, 3, 4, 3 => 168
  | 4, 3, 4, 4 => 169
  | 4, 4, 0, 0 => 232
  | 4, 4, 0, 1 => 232
  | 4, 4, 0, 2 => 224
  | 4, 4, 0, 3 => 224
  | 4, 4, 0, 4 => 92
  | 4, 4, 1, 0 => 248
  | 4, 4, 1, 1 => 248
  | 4, 4, 1, 2 => 248
  | 4, 4, 1, 3 => 248
  | 4, 4, 1, 4 => 168
  | 4, 4, 2, 0 => 232
  | 4, 4, 2, 1 => 232
  | 4, 4, 2, 2 => 232
  | 4, 4, 2, 3 => 232
  | 4, 4, 2, 4 => 232
  | 4, 4, 3, 0 => 224
  | 4, 4, 3, 1 => 224
  | 4, 4, 3, 2 => 224
  | 4, 4, 3, 3 => 224
  | 4, 4, 3, 4 => 248
  | 4, 4, 4, 0 => 224
  | 4, 4, 4, 1 => 224
  | 4, 4, 4, 2 => 224
  | 4, 4, 4, 3 => 224
  | 4, 4, 4, 4 => 224
  | _, _, _, _ => 0

def pb_i (x y z w : Nat) : Int :=
  match x, y, z, w with
  | 1, 0, 1, 0 => 58
  | 1, 0, 1, 1 => 58
  | 1, 0, 1, 2 => 4
  | 1, 0, 1, 3 => 4
  | 1, 0, 1, 4 => 4
  | 1, 0, 2, 0 => 58
  | 1, 0, 2, 1 => 58
  | 1, 0, 2, 2 => 4
  | 1, 0, 2, 3 => 4
  | 1, 0, 2, 4 => 4
  | 1, 0, 3, 0 => 58
  | 1, 0, 3, 1 => 58
  | 1, 0, 3, 2 => 4
  | 1, 0, 3, 3 => 4
  | 1, 0, 3, 4 => 4
  | 1, 0, 4, 0 => 58
  | 1, 0, 4, 1 => 58
  | 1, 0, 4, 2 => 4
  | 1, 0, 4, 3 => 4
  | 1, 0, 4, 4 => 4
  | 1, 1, 0, 1 => 26
  | 1, 1, 0, 2 => 1
  | 1, 1, 0, 3 => 2
  | 1, 1, 1, 0 => 58
  | 1, 1, 1, 1 => 56
  | 1, 1, 1, 2 => 5
  | 1, 1, 1, 3 => 5
  | 1, 1, 1, 4 => 4
  | 1, 1, 2, 0 => 58
  | 1, 1, 2, 1 => 56
  | 1, 1, 2, 2 => 5
  | 1, 1, 2, 3 => 5
  | 1, 1, 2, 4 => 4
  | 1, 1, 3, 0 => 58
  | 1, 1, 3, 1 => 56
  | 1, 1, 3, 2 => 5
  | 1, 1, 3, 3 => 5
  | 1, 1, 3, 4 => 4
  | 1, 1, 4, 0 => 58
  | 1, 1, 4, 1 => 56
  | 1, 1, 4, 2 => 5
  | 1, 1, 4, 3 => 5
  | 1, 1, 4, 4 => 4
  | 1, 2, 0, 0 => 3
  | 1, 2, 0, 1 => 23
  | 1, 2, 0, 2 => 42
  | 1, 2, 0, 3 => 11
  | 1, 2, 0, 4 => 5
  | 1, 2, 1, 0 => 55
  | 1, 2, 1, 1 => 52
  | 1, 2, 1, 2 => 52
  | 1, 2, 1, 3 => 11
  | 1, 2, 1, 4 => 5
  | 1, 2, 2, 0 => 55
  | 1, 2, 2, 1 => 52
  | 1, 2, 2, 2 => 52
  | 1, 2, 2, 3 => 11
  | 1, 2, 2, 4 => 5
  | 1, 2, 3, 0 => 55
  | 1, 2, 3, 1 => 52
  | 1, 2, 3, 2 => 52
  | 1, 2, 3, 3 => 11
  | 1, 2, 3, 4 => 5
  | 1, 2, 4, 0 => 55
  | 1, 2, 4, 1 => 52
  | 1, 2, 4, 2 => 52
  | 1, 2, 4, 3 => 11
  | 1, 2, 4, 4 => 5
  | 1, 3, 0, 0 => 3
  | 1, 3, 0, 1 => 25
  | 1, 3, 0, 2 => 44
  | 1, 3, 0, 3 => 38
  | 1, 3, 0, 4 => 15
  | 1, 3, 1, 0 => 54
  | 1, 3, 1, 1 => 53
  | 1, 3, 1, 2 => 50
  | 1, 3, 1, 3 => 38
  | 1, 3, 1, 4 => 15
  | 1, 3, 2, 0 => 54
  | 1, 3, 2, 1 => 53
  | 1, 3, 2, 2 => 50
  | 1, 3, 2, 3 => 38
  | 1, 3, 2, 4 => 15
  | 1, 3, 3, 0 => 54
  | 1, 3, 3, 1 => 53
  | 1, 3, 3, 2 => 50
  | 1, 3, 3, 3 => 38
  | 1, 3, 3, 4 => 15
  | 1, 3, 4, 0 => 54
  | 1, 3, 4, 1 => 53
  | 1, 3, 4, 2 => 50
  | 1, 3, 4, 3 => 38
  | 1, 3, 4, 4 => 15
  | 1, 4, 0, 0 => 5
  | 1, 4, 0, 1 => 5
  | 1, 4, 0, 2 => 10
  | 1, 4, 0, 3 => 37
  | 1, 4, 0, 4 => 32
  | 1, 4, 1, 0 => 56
  | 1, 4, 1, 1 => 45
  | 1, 4, 1, 2 => 37
  | 1, 4, 1, 3 => 37
  | 1, 4, 1, 4 => 32
  | 1, 4, 2, 0 => 56
  | 1, 4, 2, 1 => 45
  | 1, 4, 2, 2 => 37
  | 1, 4, 2, 3 => 37
  | 1, 4, 2, 4 => 32
  | 1, 4, 3, 0 => 56
  | 1, 4, 3, 1 => 45
  | 1, 4, 3, 2 => 37
  | 1, 4, 3, 3 => 37
  | 1, 4, 3, 4 => 32
  | 1, 4, 4, 0 => 56
  | 1, 4, 4, 1 => 45
  | 1, 4, 4, 2 => 37
  | 1, 4, 4, 3 => 37
  | 1, 4, 4, 4 => 32
  | 2, 0, 0, 2 => 52
  | 2, 0, 0, 3 => 10
  | 2, 0, 0, 4 => 8
  | 2, 0, 1, 0 => 58
  | 2, 0, 1, 1 => 58
  | 2, 0, 1, 2 => 56
  | 2, 0, 1, 3 => 14
  | 2, 0, 1, 4 => 12
  | 2, 0, 2, 0 => 116
  | 2, 0, 2, 1 => 116
  | 2, 0, 2, 2 => 112
  | 2, 0, 2, 3 => 28
  | 2, 0, 2, 4 => 24
  | 2, 0, 3, 0 => 116
  | 2, 0, 3, 1 => 116
  | 2, 0, 3, 2 => 112
  | 2, 0, 3, 3 => 28
  | 2, 0, 3, 4 => 24
  | 2, 0, 4, 0 => 116
  | 2, 0, 4, 1 => 116
  | 2, 0, 4, 2 => 112
  | 2, 0, 4, 3 => 28
  | 2, 0, 4, 4 => 24
  | 2, 1, 0, 0 => 1
  | 2, 1, 0, 1 => 30
  | 2, 1, 0, 2 => 55
  | 2, 1, 0, 3 => 16
  | 2, 1, 0, 4 => 15
  | 2, 1, 1, 0 => 59
  | 2, 1, 1, 1 => 59
  | 2, 1, 1, 2 => 59
  | 2, 1, 1, 3 => 19
  | 2, 1, 1, 4 => 16
  | 2, 1, 2, 0 => 118
  | 2, 1, 2, 1 => 118
  | 2, 1, 2, 2 => 116
  | 2, 1, 2, 3 => 38
  | 2, 1, 2, 4 => 28
  | 2, 1, 3, 0 => 118
  | 2, 1, 3, 1 => 118
  | 2, 1, 3, 2 => 116
  | 2, 1, 3, 3 => 38
  | 2, 1, 3, 4 => 28
  | 2, 1, 4, 0 => 118
  | 2, 1, 4, 1 => 118
  | 2, 1, 4, 2 => 116
  | 2, 1, 4, 3 => 38
  | 2, 1, 4, 4 => 28
  | 2, 2, 0, 0 => 4
  | 2, 2, 0, 1 => 27
  | 2, 2, 0, 2 => 50
  | 2, 2, 0, 3 => 75
  | 2, 2, 0, 4 => 81
  | 2, 2, 1, 0 => 56
  | 2, 2, 1, 1 => 56
  | 2, 2, 1, 2 => 56
  | 2, 2, 1, 3 => 75
  | 2, 2, 1, 4 => 81
  | 2, 2, 2, 0 => 112
  | 2, 2, 2, 1 => 112
  | 2, 2, 2, 2 => 112
  | 2, 2, 2, 3 => 112
  | 2, 2, 2, 4 => 92
  | 2, 2, 3, 0 => 112
  | 2, 2, 3, 1 => 112
  | 2, 2, 3, 2 => 112
  | 2, 2, 3, 3 => 112
  | 2, 2, 3, 4 => 92
  | 2, 2, 4, 0 => 112
  | 2, 2, 4, 1 => 112
  | 2, 2, 4, 2 => 112
  | 2, 2, 4, 3 => 112
  | 2, 2, 4, 4 => 92
  | 2, 3, 0, 0 => 5
  | 2, 3, 0, 1 => 30
  | 2, 3, 0, 2 => 50
  | 2, 3, 0, 3 => 70
  | 2, 3, 0, 4 => 91
  | 2, 3, 1, 0 => 56
  | 2, 3, 1, 1 => 56
  | 2, 3, 1, 2 => 56
  | 2, 3, 1, 3 => 70
  | 2, 3, 1, 4 => 91
  | 2, 3, 2, 0 => 112
  | 2, 3, 2, 1 => 112
  | 2, 3, 2, 2 => 112
  | 2, 3, 2, 3 => 108
  | 2, 3, 2, 4 => 106
  | 2, 3, 3, 0 => 112
  | 2, 3, 3, 1 => 112
  | 2, 3, 3, 2 => 112
  | 2, 3, 3, 3 => 108
  | 2, 3, 3, 4 => 106
  | 2, 3, 4, 0 => 112
  | 2, 3, 4, 1 => 112
  | 2, 3, 4, 2 => 112
  | 2, 3, 4, 3 => 108
  | 2, 3, 4, 4 => 106
  | 2, 4, 0, 0 => 5
  | 2, 4, 0, 1 => 27
  | 2, 4, 0, 2 => 42
  | 2, 4, 0, 3 => 69
  | 2, 4, 0, 4 => 56
  | 2, 4, 1, 0 => 56
  | 2, 4, 1, 1 => 56
  | 2, 4, 1, 2 => 55
  | 2, 4, 1, 3 => 69
  | 2, 4, 1, 4 => 56
  | 2, 4, 2, 0 => 112
  | 2, 4, 2, 1 => 112
  | 2, 4, 2, 2 => 106
  | 2, 4, 2, 3 => 106
  | 2, 4, 2, 4 => 88
  | 2, 4, 3, 0 => 112
  | 2, 4, 3, 1 => 112
  | 2, 4, 3, 2 => 106
  | 2, 4, 3, 3 => 106
  | 2, 4, 3, 4 => 88
  | 2, 4, 4, 0 => 112
  | 2, 4, 4, 1 => 112
  | 2, 4, 4, 2 => 106
  | 2, 4, 4, 3 => 106
  | 2, 4, 4, 4 => 88
  | 3, 0, 0, 2 => 52
  | 3, 0, 0, 3 => 30
  | 3, 0, 0, 4 => 29
  | 3, 0, 1, 0 => 58
  | 3, 0, 1, 1 => 58
  | 3, 0, 1, 2 => 56
  | 3, 0, 1, 3 => 33
  | 3, 0, 1, 4 => 32
  | 3, 0, 2, 0 => 116
  | 3, 0, 2, 1 => 116
  | 3, 0, 2, 2 => 112
  | 3, 0, 2, 3 => 47
  | 3, 0, 2, 4 => 44
  | 3, 0, 3, 0 => 174
  | 3, 0, 3, 1 => 174
  | 3, 0, 3, 2 => 168
  | 3, 0, 3, 3 => 69
  | 3, 0, 3, 4 => 66
  | 3, 0, 4, 0 => 174
  | 3, 0, 4, 1 => 174
  | 3, 0, 4, 2 => 168
  | 3, 0, 4, 3 => 69
  | 3, 0, 4, 4 => 66
  | 3, 1, 0, 0 => 1
  | 3, 1, 0, 1 => 30
  | 3, 1, 0, 2 => 57
  | 3, 1, 0, 3 => 77
  | 3, 1, 0, 4 => 45
  | 3, 1, 1, 0 => 59
  | 3, 1, 1, 1 => 59
  | 3, 1, 1, 2 => 61
  | 3, 1, 1, 3 => 82
  | 3, 1, 1, 4 => 46
  | 3, 1, 2, 0 => 118
  | 3, 1, 2, 1 => 118
  | 3, 1, 2, 2 => 118
  | 3, 1, 2, 3 => 99
  | 3, 1, 2, 4 => 58
  | 3, 1, 3, 0 => 177
  | 3, 1, 3, 1 => 177
  | 3, 1, 3, 2 => 177
  | 3, 1, 3, 3 => 147
  | 3, 1, 3, 4 => 87
  | 3, 1, 4, 0 => 177
  | 3, 1, 4, 1 => 177
  | 3, 1, 4, 2 => 177
  | 3, 1, 4, 3 => 147
  | 3, 1, 4, 4 => 87
  | 3, 2, 0, 0 => 6
  | 3, 2, 0, 1 => 27
  | 3, 2, 0, 2 => 50
  | 3, 2, 0, 3 => 80
  | 3, 2, 0, 4 => 101
  | 3, 2, 1, 0 => 58
  | 3, 2, 1, 1 => 56
  | 3, 2, 1, 2 => 56
  | 3, 2, 1, 3 => 80
  | 3, 2, 1, 4 => 101
  | 3, 2, 2, 0 => 114
  | 3, 2, 2, 1 => 112
  | 3, 2, 2, 2 => 112
  | 3, 2, 2, 3 => 118
  | 3, 2, 2, 4 => 112
  | 3, 2, 3, 0 => 171
  | 3, 2, 3, 1 => 168
  | 3, 2, 3, 2 => 168
  | 3, 2, 3, 3 => 174
  | 3, 2, 3, 4 => 159
  | 3, 2, 4, 0 => 171
  | 3, 2, 4, 1 => 168
  | 3, 2, 4, 2 => 168
  | 3, 2, 4, 3 => 174
  | 3, 2, 4, 4 => 159
  | 3, 3, 0, 0 => 5
  | 3, 3, 0, 1 => 30
  | 3, 3, 0, 2 => 50
  | 3, 3, 0, 3 => 76
  | 3, 3, 0, 4 => 100
  | 3, 3, 1, 0 => 56
  | 3, 3, 1, 1 => 56
  | 3, 3, 1, 2 => 56
  | 3, 3, 1, 3 => 76
  | 3, 3, 1, 4 => 100
  | 3, 3, 2, 0 => 112
  | 3, 3, 2, 1 => 112
  | 3, 3, 2, 2 => 112
  | 3, 3, 2, 3 => 113
  | 3, 3, 2, 4 => 113
  | 3, 3, 3, 0 => 168
  | 3, 3, 3, 1 => 168
  | 3, 3, 3, 2 => 168
  | 3, 3, 3, 3 => 168
  | 3, 3, 3, 4 => 168
  | 3, 3, 4, 0 => 168
  | 3, 3, 4, 1 => 168
  | 3, 3, 4, 2 => 168
  | 3, 3, 4, 3 => 168
  | 3, 3, 4, 4 => 168
  | 3, 4, 0, 0 => 5
  | 3, 4, 0, 1 => 27
  | 3, 4, 0, 2 => 51
  | 3, 4, 0, 3 => 75
  | 3, 4, 0, 4 => 68
  | 3, 4, 1, 0 => 56
  | 3, 4, 1, 1 => 56
  | 3, 4, 1, 2 => 61
  | 3, 4, 1, 3 => 75
  | 3, 4, 1, 4 => 68
  | 3, 4, 2, 0 => 112
  | 3, 4, 2, 1 => 112
  | 3, 4, 2, 2 => 112
  | 3, 4, 2, 3 => 112
  | 3, 4, 2, 4 => 96
  | 3, 4, 3, 0 => 168
  | 3, 4, 3, 1 => 168
  | 3, 4, 3, 2 => 168
  | 3, 4, 3, 3 => 168
  | 3, 4, 3, 4 => 144
  | 3, 4, 4, 0 => 168
  | 3, 4, 4, 1 => 168
  | 3, 4, 4, 2 => 168
  | 3, 4, 4, 3 => 168
  | 3, 4, 4, 4 => 144
  | 4, 0, 0, 2 => 52
  | 4, 0, 0, 3 => 129
  | 4, 0, 0, 4 => 32
  | 4, 0, 1, 0 => 58
  | 4, 0, 1, 1 => 58
  | 4, 0, 1, 2 => 56
  | 4, 0, 1, 3 => 132
  | 4, 0, 1, 4 => 35
  | 4, 0, 2, 0 => 116
  | 4, 0, 2, 1 => 116
  | 4, 0, 2, 2 => 112
  | 4, 0, 2, 3 => 146
  | 4, 0, 2, 4 => 47
  | 4, 0, 3, 0 => 174
  | 4, 0, 3, 1 => 174
  | 4, 0, 3, 2 => 168
  | 4, 0, 3, 3 => 168
  | 4, 0, 3, 4 => 69
  | 4, 0, 4, 0 => 232
  | 4, 0, 4, 1 => 232
  | 4, 0, 4, 2 => 224
  | 4, 0, 4, 3 => 224
  | 4, 0, 4, 4 => 92
  | 4, 1, 0, 0 => 12
  | 4, 1, 0, 1 => 41
  | 4, 1, 0, 2 => 67
  | 4, 1, 0, 3 => 116
  | 4, 1, 0, 4 => 97
  | 4, 1, 1, 0 => 70
  | 4, 1, 1, 1 => 70
  | 4, 1, 1, 2 => 71
  | 4, 1, 1, 3 => 121
  | 4, 1, 1, 4 => 98
  | 4, 1, 2, 0 => 128
  | 4, 1, 2, 1 => 128
  | 4, 1, 2, 2 => 128
  | 4, 1, 2, 3 => 138
  | 4, 1, 2, 4 => 99
  | 4, 1, 3, 0 => 186
  | 4, 1, 3, 1 => 186
  | 4, 1, 3, 2 => 186
  | 4, 1, 3, 3 => 186
  | 4, 1, 3, 4 => 127
  | 4, 1, 4, 0 => 248
  | 4, 1, 4, 1 => 248
  | 4, 1, 4, 2 => 248
  | 4, 1, 4, 3 => 248
  | 4, 1, 4, 4 => 168
  | 4, 2, 0, 0 => 9
  | 4, 2, 0, 1 => 33
  | 4, 2, 0, 2 => 56
  | 4, 2, 0, 3 => 80
  | 4, 2, 0, 4 => 121
  | 4, 2, 1, 0 => 61
  | 4, 2, 1, 1 => 62
  | 4, 2, 1, 2 => 62
  | 4, 2, 1, 3 => 80
  | 4, 2, 1, 4 => 121
  | 4, 2, 2, 0 => 117
  | 4, 2, 2, 1 => 118
  | 4, 2, 2, 2 => 118
  | 4, 2, 2, 3 => 118
  | 4, 2, 2, 4 => 132
  | 4, 2, 3, 0 => 174
  | 4, 2, 3, 1 => 174
  | 4, 2, 3, 2 => 174
  | 4, 2, 3, 3 => 174
  | 4, 2, 3, 4 => 176
  | 4, 2, 4, 0 => 232
  | 4, 2, 4, 1 => 232
  | 4, 2, 4, 2 => 232
  | 4, 2, 4, 3 => 232
  | 4, 2, 4, 4 => 232
  | 4, 3, 0, 0 => 5
  | 4, 3, 0, 1 => 30
  | 4, 3, 0, 2 => 50
  | 4, 3, 0, 3 => 76
  | 4, 3, 0, 4 => 124
  | 4, 3, 1, 0 => 56
  | 4, 3, 1, 1 => 56
  | 4, 3, 1, 2 => 56
  | 4, 3, 1, 3 => 76
  | 4, 3, 1, 4 => 124
  | 4, 3, 2, 0 => 112
  | 4, 3, 2, 1 => 112
  | 4, 3, 2, 2 => 112
  | 4, 3, 2, 3 => 113
  | 4, 3, 2, 4 => 137
  | 4, 3, 3, 0 => 168
  | 4, 3, 3, 1 => 168
  | 4, 3, 3, 2 => 168
  | 4, 3, 3, 3 => 168
  | 4, 3, 3, 4 => 192
  | 4, 3, 4, 0 => 224
  | 4, 3, 4, 1 => 224
  | 4, 3, 4, 2 => 224
  | 4, 3, 4, 3 => 224
  | 4, 3, 4, 4 => 248
  | 4, 4, 0, 0 => 5
  | 4, 4, 0, 1 => 27
  | 4, 4, 0, 2 => 51
  | 4, 4, 0, 3 => 75
  | 4, 4, 0, 4 => 100
  | 4, 4, 1, 0 => 56
  | 4, 4, 1, 1 => 56
  | 4, 4, 1, 2 => 61
  | 4, 4, 1, 3 => 75
  | 4, 4, 1, 4 => 100
  | 4, 4, 2, 0 => 112
  | 4, 4, 2, 1 => 112
  | 4, 4, 2, 2 => 112
  | 4, 4, 2, 3 => 112
  | 4, 4, 2, 4 => 121
  | 4, 4, 3, 0 => 168
  | 4, 4, 3, 1 => 168
  | 4, 4, 3, 2 => 168
  | 4, 4, 3, 3 => 168
  | 4, 4, 3, 4 => 169
  | 4, 4, 4, 0 => 224
  | 4, 4, 4, 1 => 224
  | 4, 4, 4, 2 => 224
  | 4, 4, 4, 3 => 224
  | 4, 4, 4, 4 => 224
  | _, _, _, _ => 0

def pg_i (x y z w : Nat) : Int :=
  match x, y, z, w with
  | 1, 0, 0, 1 => 56
  | 1, 0, 0, 2 => 56
  | 1, 0, 0, 3 => 56
  | 1, 0, 0, 4 => 56
  | 2, 0, 0, 1 => 56
  | 2, 0, 0, 2 => 112
  | 2, 0, 0, 3 => 112
  | 2, 0, 0, 4 => 112
  | 2, 0, 1, 0 => 55
  | 2, 0, 1, 1 => 55
  | 2, 0, 1, 2 => 108
  | 2, 0, 1, 3 => 108
  | 2, 0, 1, 4 => 108
  | 2, 1, 0, 0 => 55
  | 2, 1, 0, 1 => 55
  | 2, 1, 0, 2 => 108
  | 2, 1, 0, 3 => 108
  | 2, 1, 0, 4 => 108
  | 2, 1, 1, 0 => 52
  | 2, 1, 1, 1 => 53
  | 2, 1, 1, 2 => 104
  | 2, 1, 1, 3 => 104
  | 2, 1, 1, 4 => 104
  | 3, 0, 0, 1 => 56
  | 3, 0, 0, 2 => 112
  | 3, 0, 0, 3 => 168
  | 3, 0, 0, 4 => 168
  | 3, 0, 1, 0 => 58
  | 3, 0, 1, 1 => 58
  | 3, 0, 1, 2 => 110
  | 3, 0, 1, 3 => 165
  | 3, 0, 1, 4 => 165
  | 3, 0, 2, 0 => 100
  | 3, 0, 2, 1 => 100
  | 3, 0, 2, 2 => 104
  | 3, 0, 2, 3 => 141
  | 3, 0, 2, 4 => 141
  | 3, 0, 3, 0 => 99
  | 3, 0, 3, 1 => 99
  | 3, 0, 3, 2 => 99
  | 3, 0, 3, 3 => 99
  | 3, 0, 3, 4 => 99
  | 3, 1, 0, 0 => 58
  | 3, 1, 0, 1 => 58
  | 3, 1, 0, 2 => 110
  | 3, 1, 0, 3 => 165
  | 3, 1, 0, 4 => 165
  | 3, 1, 1, 0 => 54
  | 3, 1, 1, 1 => 55
  | 3, 1, 1, 2 => 106
  | 3, 1, 1, 3 => 159
  | 3, 1, 1, 4 => 159
  | 3, 1, 2, 0 => 80
  | 3, 1, 2, 1 => 80
  | 3, 1, 2, 2 => 80
  | 3, 1, 2, 3 => 120
  | 3, 1, 2, 4 => 120
  | 3, 1, 3, 0 => 39
  | 3, 1, 3, 1 => 39
  | 3, 1, 3, 2 => 39
  | 3, 1, 3, 3 => 39
  | 3, 1, 3, 4 => 39
  | 3, 2, 0, 0 => 100
  | 3, 2, 0, 1 => 100
  | 3, 2, 0, 2 => 104
  | 3, 2, 0, 3 => 141
  | 3, 2, 0, 4 => 141
  | 3, 2, 1, 0 => 80
  | 3, 2, 1, 1 => 80
  | 3, 2, 1, 2 => 80
  | 3, 2, 1, 3 => 120
  | 3, 2, 1, 4 => 120
  | 3, 3, 0, 0 => 99
  | 3, 3, 0, 1 => 99
  | 3, 3, 0, 2 => 99
  | 3, 3, 0, 3 => 99
  | 3, 3, 0, 4 => 99
  | 3, 3, 1, 0 => 39
  | 3, 3, 1, 1 => 39
  | 3, 3, 1, 2 => 39
  | 3, 3, 1, 3 => 39
  | 3, 3, 1, 4 => 39
  | 4, 0, 0, 1 => 56
  | 4, 0, 0, 2 => 112
  | 4, 0, 0, 3 => 168
  | 4, 0, 0, 4 => 224
  | 4, 0, 1, 0 => 58
  | 4, 0, 1, 1 => 58
  | 4, 0, 1, 2 => 110
  | 4, 0, 1, 3 => 165
  | 4, 0, 1, 4 => 220
  | 4, 0, 2, 0 => 109
  | 4, 0, 2, 1 => 109
  | 4, 0, 2, 2 => 113
  | 4, 0, 2, 3 => 151
  | 4, 0, 2, 4 => 200
  | 4, 0, 3, 0 => 124
  | 4, 0, 3, 1 => 124
  | 4, 0, 3, 2 => 126
  | 4, 0, 3, 3 => 126
  | 4, 0, 3, 4 => 160
  | 4, 0, 4, 0 => 132
  | 4, 0, 4, 1 => 132
  | 4, 0, 4, 2 => 132
  | 4, 0, 4, 3 => 132
  | 4, 0, 4, 4 => 132
  | 4, 1, 0, 0 => 58
  | 4, 1, 0, 1 => 58
  | 4, 1, 0, 2 => 110
  | 4, 1, 0, 3 => 165
  | 4, 1, 0, 4 => 220
  | 4, 1, 1, 0 => 57
  | 4, 1, 1, 1 => 58
  | 4, 1, 1, 2 => 110
  | 4, 1, 1, 3 => 162
  | 4, 1, 1, 4 => 216
  | 4, 1, 2, 0 => 104
  | 4, 1, 2, 1 => 104
  | 4, 1, 2, 2 => 104
  | 4, 1, 2, 3 => 144
  | 4, 1, 2, 4 => 192
  | 4, 1, 3, 0 => 93
  | 4, 1, 3, 1 => 93
  | 4, 1, 3, 2 => 93
  | 4, 1, 3, 3 => 93
  | 4, 1, 3, 4 => 124
  | 4, 1, 4, 0 => 80
  | 4, 1, 4, 1 => 80
  | 4, 1, 4, 2 => 80
  | 4, 1, 4, 3 => 80
  | 4, 1, 4, 4 => 80
  | 4, 2, 0, 0 => 109
  | 4, 2, 0, 1 => 109
  | 4, 2, 0, 2 => 113
  | 4, 2, 0, 3 => 151
  | 4, 2, 0, 4 => 200
  | 4, 2, 1, 0 => 104
  | 4, 2, 1, 1 => 104
  | 4, 2, 1, 2 => 104
  | 4, 2, 1, 3 => 144
  | 4, 2, 1, 4 => 192
  | 4, 2, 2, 0 => 30
  | 4, 2, 2, 1 => 31
  | 4, 2, 2, 2 => 31
  | 4, 2, 2, 3 => 31
  | 4, 2, 2, 4 => 40
  | 4, 2, 3, 0 => 13
  | 4, 2, 3, 1 => 13
  | 4, 2, 3, 2 => 13
  | 4, 2, 3, 3 => 13
  | 4, 2, 3, 4 => 16
  | 4, 2, 4, 0 => 16
  | 4, 2, 4, 1 => 16
  | 4, 2, 4, 2 => 16
  | 4, 2, 4, 3 => 16
  | 4, 2, 4, 4 => 16
  | 4, 3, 0, 0 => 124
  | 4, 3, 0, 1 => 124
  | 4, 3, 0, 2 => 126
  | 4, 3, 0, 3 => 126
  | 4, 3, 0, 4 => 160
  | 4, 3, 1, 0 => 93
  | 4, 3, 1, 1 => 93
  | 4, 3, 1, 2 => 93
  | 4, 3, 1, 3 => 93
  | 4, 3, 1, 4 => 124
  | 4, 3, 2, 0 => 13
  | 4, 3, 2, 1 => 13
  | 4, 3, 2, 2 => 13
  | 4, 3, 2, 3 => 13
  | 4, 3, 2, 4 => 16
  | 4, 4, 0, 0 => 132
  | 4, 4, 0, 1 => 132
  | 4, 4, 0, 2 => 132
  | 4, 4, 0, 3 => 132
  | 4, 4, 0, 4 => 132
  | 4, 4, 1, 0 => 80
  | 4, 4, 1, 1 => 80
  | 4, 4, 1, 2 => 80
  | 4, 4, 1, 3 => 80
  | 4, 4, 1, 4 => 80
  | 4, 4, 2, 0 => 16
  | 4, 4, 2, 1 => 16
  | 4, 4, 2, 2 => 16
  | 4, 4, 2, 3 => 16
  | 4, 4, 2, 4 => 16
  | _, _, _, _ => 0


-- ============================================================================
-- 3. UNIVERSAL FEASIBILITY, EFF >= 28/31, NPT, IR, AND 238,471-CORNER AUDIT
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
  let effOk := (opt == 0) || (31 * wfM2 a1 b1 g1 ≥ 28 * opt * D)
  feas && effOk

def checkAll125Local : Bool :=
  (List.range 5).all fun a1 =>
    (List.range 5).all fun b1 =>
      (List.range 5).all fun g1 =>
        checkStateLocal a1 b1 g1

theorem universal_feas_and_eff_28_31 : checkAll125Local = true := by decide

def checkAll625NptIr : Bool :=
  (List.range 5).all fun a1 =>
    (List.range 5).all fun b1 =>
      (List.range 5).all fun g1 =>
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

theorem universal_npt_and_ir : checkAll625NptIr = true := by decide

theorem tight_28_31_witness : 31 * wfM2 0 0 1 = 28 * optM2 0 0 1 * D := by decide

theorem conv_comb_le (a b U m d : Int) (hm0 : 0 ≤ m) (hmd : m ≤ d) (ha : a ≤ U) (hb : b ≤ U) :
    (d - m) * a + m * b ≤ d * U := by
  have h1 : (d - m) * a ≤ (d - m) * U := Int.mul_le_mul_of_nonneg_left ha (by omega)
  have h2 : m * b ≤ m * U := Int.mul_le_mul_of_nonneg_left hb hm0
  have h3 : (d - m) * U + m * U = d * U := by rw [Int.sub_mul]; omega
  omega

theorem multilinear_cube_le_of_corners
    (c0 cA cB cG cAB U mA dA mB dB mG dG : Int)
    (hmA0 : 0 ≤ mA) (hmAd : mA ≤ dA)
    (hmB0 : 0 ≤ mB) (hmBd : mB ≤ dB)
    (hmG0 : 0 ≤ mG) (hmGd : mG ≤ dG)
    (h000 : c0 ≤ U) (h001 : c0 + cG ≤ U) (h010 : c0 + cB ≤ U) (h011 : c0 + cB + cG ≤ U)
    (h100 : c0 + cA ≤ U) (h101 : c0 + cA + cG ≤ U) (h110 : c0 + cA + cB + cAB ≤ U)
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
    simp only [Int.mul_add, Int.sub_mul, Int.mul_sub, Int.mul_assoc]; omega
  have hr : dA * (dB * (dG * U)) = dA * dB * dG * U := by simp only [Int.mul_assoc]
  omega

def cornerOpts (r1 : Nat) : List (Nat × Int × Nat × Nat) :=
  let base : List (Nat × Int × Nat × Nat) :=
    if r1 > 0 then [(r1, 0, 0, 0), (r1, 1, 2, r1)] else [(0, 0, 0, 0)]
  let strict := (List.range 5).foldl (fun acc s =>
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

def checkCornerTriple (u11 u12 u13 u14 u21 u22 u23 u24 u31 u32 u33 u34 : Int)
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
  (1 * cov1 - pay ≤ u11) && (2 * cov1 - pay ≤ u12) && (3 * cov1 - pay ≤ u13) && (4 * cov1 - pay ≤ u14) &&
  (1 * cov2 - pay ≤ u21) && (2 * cov2 - pay ≤ u22) && (3 * cov2 - pay ≤ u23) && (4 * cov2 - pay ≤ u24) &&
  (1 * cov3 - pay ≤ u31) && (2 * cov3 - pay ≤ u32) && (3 * cov3 - pay ≤ u33) && (4 * cov3 - pay ≤ u34)

def checkAllCornersFor (ar1 br1 : Nat) : Bool :=
  let aOpts := cornerOpts ar1
  let bOpts := cornerOpts br1
  (List.range 5).all fun gr1 =>
    let gOpts := cornerOpts gr1
    let u11 := uTrueOf ar1 br1 gr1 1 1; let u12 := uTrueOf ar1 br1 gr1 1 2
    let u13 := uTrueOf ar1 br1 gr1 1 3; let u14 := uTrueOf ar1 br1 gr1 1 4
    let u21 := uTrueOf ar1 br1 gr1 2 1; let u22 := uTrueOf ar1 br1 gr1 2 2
    let u23 := uTrueOf ar1 br1 gr1 2 3; let u24 := uTrueOf ar1 br1 gr1 2 4
    let u31 := uTrueOf ar1 br1 gr1 3 1; let u32 := uTrueOf ar1 br1 gr1 3 2
    let u33 := uTrueOf ar1 br1 gr1 3 3; let u34 := uTrueOf ar1 br1 gr1 3 4
    aOpts.all fun oA =>
      bOpts.all fun oB =>
        gOpts.all fun oG =>
          checkCornerTriple u11 u12 u13 u14 u21 u22 u23 u24 u31 u32 u33 u34 oA oB oG

theorem universal_corners_0_0 : checkAllCornersFor 0 0 = true := by decide
theorem universal_corners_0_1 : checkAllCornersFor 0 1 = true := by decide
theorem universal_corners_0_2 : checkAllCornersFor 0 2 = true := by decide
theorem universal_corners_0_3 : checkAllCornersFor 0 3 = true := by decide
theorem universal_corners_0_4 : checkAllCornersFor 0 4 = true := by decide
theorem universal_corners_1_0 : checkAllCornersFor 1 0 = true := by decide
theorem universal_corners_1_1 : checkAllCornersFor 1 1 = true := by decide
theorem universal_corners_1_2 : checkAllCornersFor 1 2 = true := by decide
theorem universal_corners_1_3 : checkAllCornersFor 1 3 = true := by decide
theorem universal_corners_1_4 : checkAllCornersFor 1 4 = true := by decide
theorem universal_corners_2_0 : checkAllCornersFor 2 0 = true := by decide
theorem universal_corners_2_1 : checkAllCornersFor 2 1 = true := by decide
theorem universal_corners_2_2 : checkAllCornersFor 2 2 = true := by decide
theorem universal_corners_2_3 : checkAllCornersFor 2 3 = true := by decide
theorem universal_corners_2_4 : checkAllCornersFor 2 4 = true := by decide
theorem universal_corners_3_0 : checkAllCornersFor 3 0 = true := by decide
theorem universal_corners_3_1 : checkAllCornersFor 3 1 = true := by decide
theorem universal_corners_3_2 : checkAllCornersFor 3 2 = true := by decide
theorem universal_corners_3_3 : checkAllCornersFor 3 3 = true := by decide
theorem universal_corners_3_4 : checkAllCornersFor 3 4 = true := by decide
theorem universal_corners_4_0 : checkAllCornersFor 4 0 = true := by decide
theorem universal_corners_4_1 : checkAllCornersFor 4 1 = true := by decide
theorem universal_corners_4_2 : checkAllCornersFor 4 2 = true := by decide
theorem universal_corners_4_3 : checkAllCornersFor 4 3 = true := by decide
theorem universal_corners_4_4 : checkAllCornersFor 4 4 = true := by decide

-- ============================================================================
-- 4. LOWER HALF IN THE SHARED `RandMech` / `Axioms` CLASS — ZERO SORRY
-- ============================================================================

def secondV (P : Prof) (m : Nat) : Nat :=
  if P m 4 ≥ 2 then 4
  else if P m 4 = 1 then (if P m 3 > 0 then 3 else if P m 2 > 0 then 2 else if P m 1 > 0 then 1 else 0)
  else if P m 3 ≥ 2 then 3
  else if P m 3 = 1 then (if P m 2 > 0 then 2 else if P m 1 > 0 then 1 else 0)
  else if P m 2 ≥ 2 then 2
  else if P m 2 = 1 then (if P m 1 > 0 then 1 else 0)
  else if P m 1 ≥ 2 then 1
  else 0

def mech28_31 : RandMech where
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

theorem topV_le4 (P : Prof) (m : Nat) : topV P m ≤ 4 := by
  unfold topV
  by_cases h4 : P m 4 > 0
  · simp [h4]
  · by_cases h3 : P m 3 > 0
    · simp [h4, h3]
    · by_cases h2 : P m 2 > 0
      · simp [h4, h3, h2]
      · by_cases h1 : P m 1 > 0 <;> simp [h4, h3, h2, h1]

theorem topV_pos_mem (P : Prof) (m : Nat) (h : topV P m > 0) : P m (topV P m) > 0 := by
  unfold topV at h ⊢
  by_cases h4 : P m 4 > 0
  · simp [h4]
  · by_cases h3 : P m 3 > 0
    · simp [h4, h3]
    · by_cases h2 : P m 2 > 0
      · simp [h4, h3, h2]
      · by_cases h1 : P m 1 > 0
        · simp [h4, h3, h2, h1]
        · simp [h4, h3, h2, h1] at h

theorem topV_ge_of_pos (P : Prof) (m v : Nat) (hv1 : 1 ≤ v) (hv4 : v ≤ 4) (hp : P m v > 0) :
    v ≤ topV P m := by
  unfold topV
  have hv : v = 1 ∨ v = 2 ∨ v = 3 ∨ v = 4 := by omega
  rcases hv with rfl | rfl | rfl | rfl
  · by_cases h4 : P m 4 > 0
    · simp [h4]
    · by_cases h3 : P m 3 > 0
      · simp [h4, h3]
      · by_cases h2 : P m 2 > 0 <;> simp [h4, h3, h2, hp]
  · by_cases h4 : P m 4 > 0
    · simp [h4]
    · by_cases h3 : P m 3 > 0 <;> simp [h4, h3, hp]
  · by_cases h4 : P m 4 > 0 <;> simp [h4, hp]
  · simp [hp]

theorem secondV_le_topV (P : Prof) (m : Nat) : secondV P m ≤ topV P m := by
  unfold secondV topV
  by_cases h4 : P m 4 ≥ 2
  · simp [h4, show P m 4 > 0 by omega]
  · by_cases h41 : P m 4 = 1
    · rw [h41]; simp only [show ¬((1 : Nat) ≥ 2) by decide, show (1 : Nat) > 0 by decide, ↓reduceIte]
      by_cases h3 : P m 3 > 0
      · simp [h3]
      · by_cases h2 : P m 2 > 0
        · simp [h3, h2]
        · by_cases h1 : P m 1 > 0 <;> simp [h3, h2, h1]
    · have h40 : ¬(P m 4 > 0) := by omega
      simp only [h4, ↓reduceIte, h41, h40]
      by_cases h3 : P m 3 ≥ 2
      · simp [h3, show P m 3 > 0 by omega]
      · by_cases h31 : P m 3 = 1
        · rw [h31]; simp only [show ¬((1 : Nat) ≥ 2) by decide, show (1 : Nat) > 0 by decide, ↓reduceIte]
          by_cases h2 : P m 2 > 0
          · simp [h2]
          · by_cases h1 : P m 1 > 0 <;> simp [h2, h1]
        · have h30 : ¬(P m 3 > 0) := by omega
          simp only [h3, ↓reduceIte, h31, h30]
          by_cases h2 : P m 2 ≥ 2
          · simp [h2, show P m 2 > 0 by omega]
          · by_cases h21 : P m 2 = 1
            · rw [h21]; simp only [show ¬((1 : Nat) ≥ 2) by decide, show (1 : Nat) > 0 by decide, ↓reduceIte]
              by_cases h1 : P m 1 > 0 <;> simp [h1]
            · have h20 : ¬(P m 2 > 0) := by omega
              simp only [h2, ↓reduceIte, h21, h20]
              by_cases h1 : P m 1 ≥ 2
              · simp [h1, show P m 1 > 0 by omega]
              · simp [h1]

theorem opt_eq_optM2 (P : Prof) : opt P = optM2 (topV P 1) (topV P 2) (topV P 3) := by
  unfold opt optM2; split <;> omega

theorem state_local_ok {a b g : Nat} (ha : a ≤ 4) (hb : b ≤ 4) (hg : g ≤ 4) :
    qa_i a b g ≥ 0 ∧ qb_i a b g ≥ 0 ∧ qab_i a b g ≥ 0 ∧ qg_i a b g ≥ 0 ∧
    qa_i a b g + qb_i a b g + qab_i a b g + qg_i a b g ≤ D ∧
    (optM2 a b g = 0 ∨ 31 * wfM2 a b g ≥ 28 * optM2 a b g * D) := by
  have h := universal_feas_and_eff_28_31
  unfold checkAll125Local at h
  rw [List.all_eq_true] at h
  have h1 := h a (List.mem_range.mpr (by omega))
  rw [List.all_eq_true] at h1
  have h2 := h1 b (List.mem_range.mpr (by omega))
  rw [List.all_eq_true] at h2
  have h3 := h2 g (List.mem_range.mpr (by omega))
  unfold checkStateLocal at h3
  simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, beq_iff_eq] at h3
  exact ⟨h3.1.1.1.1.1, h3.1.1.1.1.2, h3.1.1.1.2, h3.1.1.2, h3.1.2, h3.2⟩

theorem state_npt_ir_ok {a b g : Nat} (ha : a ≤ 4) (hb : b ≤ 4) (hg : g ≤ 4) :
    (∀ a2, a2 ≤ a → a > 0 → 0 ≤ pa_i a a2 b g ∧ pa_i a a2 b g ≤ (a : Int) * (qa_i a b g + qab_i a b g)) ∧
    (∀ b2, b2 ≤ b → b > 0 → 0 ≤ pb_i b a b2 g ∧ pb_i b a b2 g ≤ (b : Int) * (qb_i a b g + qab_i a b g)) ∧
    (∀ g2, g2 ≤ g → g > 0 → 0 ≤ pg_i g a b g2 ∧ pg_i g a b g2 ≤ (g : Int) * qg_i a b g) := by
  have h := universal_npt_and_ir
  unfold checkAll625NptIr at h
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

def checkZeroSupport : Bool :=
  (List.range 5).all fun a =>
    (List.range 5).all fun b =>
      (List.range 5).all fun g =>
        ((a != 0) || (qa_i a b g == 0 && qab_i a b g == 0)) &&
        ((b != 0) || (qb_i a b g == 0 && qab_i a b g == 0)) &&
        ((g != 0) || (qg_i a b g == 0))

theorem zero_support_ok : checkZeroSupport = true := by decide

theorem zero_support_facts {a b g : Nat} (ha : a ≤ 4) (hb : b ≤ 4) (hg : g ≤ 4) :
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

theorem mech_sumX1 (P : Prof) :
    sumV (mech28_31.X P 1) = qa_i (topV P 1) (topV P 2) (topV P 3) + qab_i (topV P 1) (topV P 2) (topV P 3) := by
  have hz := zero_support_facts (topV_le4 P 1) (topV_le4 P 2) (topV_le4 P 3)
  have ht := topV_le4 P 1
  unfold sumV mech28_31; dsimp only
  have hc : topV P 1 = 0 ∨ topV P 1 = 1 ∨ topV P 1 = 2 ∨ topV P 1 = 3 ∨ topV P 1 = 4 := by omega
  rcases hc with h | h | h | h | h
  · have := hz.1 h; rw [h] at this ⊢; simp; omega
  · rw [h]; simp
  · rw [h]; simp
  · rw [h]; simp
  · rw [h]; simp

theorem mech_sumX2 (P : Prof) :
    sumV (mech28_31.X P 2) = qb_i (topV P 1) (topV P 2) (topV P 3) + qab_i (topV P 1) (topV P 2) (topV P 3) := by
  have hz := zero_support_facts (topV_le4 P 1) (topV_le4 P 2) (topV_le4 P 3)
  have ht := topV_le4 P 2
  unfold sumV mech28_31; dsimp only
  have hc : topV P 2 = 0 ∨ topV P 2 = 1 ∨ topV P 2 = 2 ∨ topV P 2 = 3 ∨ topV P 2 = 4 := by omega
  rcases hc with h | h | h | h | h
  · have := hz.2.1 h; rw [h] at this ⊢; simp; omega
  · rw [h]; simp
  · rw [h]; simp
  · rw [h]; simp
  · rw [h]; simp

theorem mech_sumX3 (P : Prof) :
    sumV (mech28_31.X P 3) = qg_i (topV P 1) (topV P 2) (topV P 3) := by
  have hz := zero_support_facts (topV_le4 P 1) (topV_le4 P 2) (topV_le4 P 3)
  have ht := topV_le4 P 3
  unfold sumV mech28_31; dsimp only
  have hc : topV P 3 = 0 ∨ topV P 3 = 1 ∨ topV P 3 = 2 ∨ topV P 3 = 3 ∨ topV P 3 = 4 := by omega
  rcases hc with h | h | h | h | h
  · have := hz.2.2 h; rw [h] at this ⊢; simp; omega
  · rw [h]; simp
  · rw [h]; simp
  · rw [h]; simp
  · rw [h]; simp

theorem mech_sumY (P : Prof) :
    sumV (fun a => sumV (mech28_31.Y P a)) = qab_i (topV P 1) (topV P 2) (topV P 3) := by
  have hz := zero_support_facts (topV_le4 P 1) (topV_le4 P 2) (topV_le4 P 3)
  have ha := topV_le4 P 1; have hb := topV_le4 P 2
  unfold sumV mech28_31; dsimp only
  have hca : topV P 1 = 0 ∨ topV P 1 = 1 ∨ topV P 1 = 2 ∨ topV P 1 = 3 ∨ topV P 1 = 4 := by omega
  have hcb : topV P 2 = 0 ∨ topV P 2 = 1 ∨ topV P 2 = 2 ∨ topV P 2 = 3 ∨ topV P 2 = 4 := by omega
  rcases hca with h | h | h | h | h <;> rcases hcb with g | g | g | g | g
  all_goals first
    | (have := hz.1 h; rw [h, g] at this ⊢; simp; omega)
    | (have := hz.2.1 g; rw [h, g] at this ⊢; simp; omega)
    | (rw [h, g]; simp)

theorem mech_W_eq (P : Prof) :
    W mech28_31 P = wfM2 (topV P 1) (topV P 2) (topV P 3) := by
  have ha := topV_le4 P 1; have hb := topV_le4 P 2; have hg := topV_le4 P 3
  have hW1 : sumV (fun v => (v : Int) * mech28_31.X P 1 v) =
      (topV P 1 : Int) * (qa_i (topV P 1) (topV P 2) (topV P 3) + qab_i (topV P 1) (topV P 2) (topV P 3)) := by
    unfold sumV mech28_31; dsimp only
    have hc : topV P 1 = 0 ∨ topV P 1 = 1 ∨ topV P 1 = 2 ∨ topV P 1 = 3 ∨ topV P 1 = 4 := by omega
    rcases hc with h | h | h | h | h <;> rw [h] <;> simp
  have hW2 : sumV (fun v => (v : Int) * mech28_31.X P 2 v) =
      (topV P 2 : Int) * (qb_i (topV P 1) (topV P 2) (topV P 3) + qab_i (topV P 1) (topV P 2) (topV P 3)) := by
    unfold sumV mech28_31; dsimp only
    have hc : topV P 2 = 0 ∨ topV P 2 = 1 ∨ topV P 2 = 2 ∨ topV P 2 = 3 ∨ topV P 2 = 4 := by omega
    rcases hc with h | h | h | h | h <;> rw [h] <;> simp
  have hW3 : sumV (fun v => (v : Int) * mech28_31.X P 3 v) =
      (topV P 3 : Int) * qg_i (topV P 1) (topV P 2) (topV P 3) := by
    unfold sumV mech28_31; dsimp only
    have hc : topV P 3 = 0 ∨ topV P 3 = 1 ∨ topV P 3 = 2 ∨ topV P 3 = 3 ∨ topV P 3 = 4 := by omega
    rcases hc with h | h | h | h | h <;> rw [h] <;> simp
  unfold W wfM2; rw [hW1, hW2, hW3]
  have hcast : ((topV P 1 + topV P 2 : Nat) : Int) = (topV P 1 : Int) + (topV P 2 : Int) := Int.natCast_add _ _
  rw [hcast, Int.mul_add, Int.mul_add, Int.add_mul]; omega

def evalCorner (mt vt : Nat) (oA oB oG : Nat × Int × Nat × Nat) : Int :=
  let (na1, alA, pmA, subA) := oA
  let (nb1, alB, pmB, subB) := oB
  let (ng1, alG, pmG, subG) := oG
  let qa := qa_i na1 nb1 ng1; let qb := qb_i na1 nb1 ng1
  let qab := qab_i na1 nb1 ng1; let qg := qg_i na1 nb1 ng1
  let cov : Int :=
    match mt with
    | 1 => alA * (qa + qab) + alG * qg
    | 2 => alB * (qb + qab) + alG * qg
    | _ => (alA * alB) * qab + alG * qg
  let pA : Int := match pmA with | 0 => 0 | 1 => pa_i na1 subA nb1 ng1 | _ => (na1 : Int) * (qa + qab)
  let pB : Int := match pmB with | 0 => 0 | 1 => pb_i nb1 na1 subB ng1 | _ => (nb1 : Int) * (qb + qab)
  let pG : Int := match pmG with | 0 => 0 | 1 => pg_i ng1 na1 nb1 subG | _ => (ng1 : Int) * qg
  (vt : Int) * cov - (pA + pB + pG)

theorem corner_le_uTrue {ar1 br1 gr1 mt vt : Nat}
    (ha : ar1 ≤ 4) (hb : br1 ≤ 4) (hg : gr1 ≤ 4)
    (hm : 1 ≤ mt ∧ mt ≤ 3) (hv : 1 ≤ vt ∧ vt ≤ 4)
    {oA oB oG} (hA : oA ∈ cornerOpts ar1) (hB : oB ∈ cornerOpts br1) (hG : oG ∈ cornerOpts gr1) :
    evalCorner mt vt oA oB oG ≤ uTrueOf ar1 br1 gr1 mt vt := by
  have hall : checkAllCornersFor ar1 br1 = true := by
    have hca : ar1 = 0 ∨ ar1 = 1 ∨ ar1 = 2 ∨ ar1 = 3 ∨ ar1 = 4 := by omega
    have hcb : br1 = 0 ∨ br1 = 1 ∨ br1 = 2 ∨ br1 = 3 ∨ br1 = 4 := by omega
    rcases hca with rfl | rfl | rfl | rfl | rfl <;> rcases hcb with rfl | rfl | rfl | rfl | rfl
    · exact universal_corners_0_0
    · exact universal_corners_0_1
    · exact universal_corners_0_2
    · exact universal_corners_0_3
    · exact universal_corners_0_4
    · exact universal_corners_1_0
    · exact universal_corners_1_1
    · exact universal_corners_1_2
    · exact universal_corners_1_3
    · exact universal_corners_1_4
    · exact universal_corners_2_0
    · exact universal_corners_2_1
    · exact universal_corners_2_2
    · exact universal_corners_2_3
    · exact universal_corners_2_4
    · exact universal_corners_3_0
    · exact universal_corners_3_1
    · exact universal_corners_3_2
    · exact universal_corners_3_3
    · exact universal_corners_3_4
    · exact universal_corners_4_0
    · exact universal_corners_4_1
    · exact universal_corners_4_2
    · exact universal_corners_4_3
    · exact universal_corners_4_4
  unfold checkAllCornersFor at hall
  rw [List.all_eq_true] at hall
  have h2 := hall gr1 (List.mem_range.mpr (by omega))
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
  have hvt : vt = 1 ∨ vt = 2 ∨ vt = 3 ∨ vt = 4 := by omega
  rcases hmt with rfl | rfl | rfl <;> rcases hvt with rfl | rfl | rfl | rfl
  · exact h5.1.1.1.1.1.1.1.1.1.1.1
  · exact h5.1.1.1.1.1.1.1.1.1.1.2
  · exact h5.1.1.1.1.1.1.1.1.1.2
  · exact h5.1.1.1.1.1.1.1.1.2
  · exact h5.1.1.1.1.1.1.1.2
  · exact h5.1.1.1.1.1.1.2
  · exact h5.1.1.1.1.1.2
  · exact h5.1.1.1.1.2
  · exact h5.1.1.1.2
  · exact h5.1.1.2
  · exact h5.1.2
  · exact h5.2

theorem uTrue_nonneg {ar1 br1 gr1 mt vt : Nat}
    (ha : ar1 ≤ 4) (hb : br1 ≤ 4) (hg : gr1 ≤ 4)
    (hm : 1 ≤ mt ∧ mt ≤ 3) (hv : 1 ≤ vt ∧ vt ≤ 4) :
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

theorem mem_cornerOpts_zero (r : Nat) (hr : r ≤ 4) : (r, (0 : Int), 0, 0) ∈ cornerOpts r := by
  have hc : r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 ∨ r = 4 := by omega
  rcases hc with rfl | rfl | rfl | rfl | rfl <;> decide

theorem mem_cornerOpts_tie (r : Nat) (hr : r ≤ 4) (hp : r > 0) : (r, (1 : Int), 2, r) ∈ cornerOpts r := by
  have hc : r = 1 ∨ r = 2 ∨ r = 3 ∨ r = 4 := by omega
  rcases hc with rfl | rfl | rfl | rfl <;> decide

theorem mem_cornerOpts_strict_tie (r s : Nat) (hr : r ≤ 4) (hs : s ≤ 4) (hgt : s > r) :
    (s, (1 : Int), 2, s) ∈ cornerOpts r := by
  have hcr : r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 := by omega
  have hcs : s = 1 ∨ s = 2 ∨ s = 3 ∨ s = 4 := by omega
  rcases hcr with rfl | rfl | rfl | rfl <;> rcases hcs with rfl | rfl | rfl | rfl <;> first | omega | decide

theorem mem_cornerOpts_strict_uniq (r s sub : Nat) (hr : r ≤ 4) (hs : s ≤ 4) (hgt : s > r)
    (hsub1 : r ≤ sub) (hsub2 : sub < s) :
    (s, (1 : Int), 1, sub) ∈ cornerOpts r := by
  have hcr : r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 := by omega
  have hcs : s = 1 ∨ s = 2 ∨ s = 3 ∨ s = 4 := by omega
  have hcsub : sub = 0 ∨ sub = 1 ∨ sub = 2 ∨ sub = 3 := by omega
  rcases hcr with rfl | rfl | rfl | rfl <;> rcases hcs with rfl | rfl | rfl | rfl <;> rcases hcsub with rfl | rfl | rfl | rfl
  all_goals first | omega | decide

def rem1 (P : Prof) (m v : Nat) : Prof :=
  fun x y => if x = m ∧ y = v then P x y - 1 else P x y

theorem topV_add1_same (R P : Prof) (m v : Nat) (hv : 1 ≤ v ∧ v ≤ 4)
    (hP : ∀ y, P m y = R m y + (if y = v then 1 else 0)) :
    topV P m = max (topV R m) v ∧
    (v > topV R m → P m v = 1 ∧ secondV P m = topV R m) ∧
    (v = topV R m → P m v ≥ 2) := by
  have h1 := hP 1; have h2 := hP 2; have h3 := hP 3; have h4 := hP 4
  have hv_c : v = 1 ∨ v = 2 ∨ v = 3 ∨ v = 4 := by omega
  rcases hv_c with rfl | rfl | rfl | rfl
  all_goals
    simp at h1 h2 h3 h4
    unfold topV secondV
    rw [h1, h2, h3, h4]
    by_cases c4 : R m 4 > 0 <;> by_cases c3 : R m 3 > 0 <;> by_cases c2 : R m 2 > 0 <;> by_cases c1 : R m 1 > 0 <;> simp_all <;> omega

theorem topV_eq_of_ch_eq (R P : Prof) (m : Nat) (h : ∀ y, P m y = R m y) :
    topV P m = topV R m := by
  unfold topV; rw [h 4, h 3, h 2, h 1]

theorem topV_add2_same (R P : Prof) (m v : Nat) (hv : 1 ≤ v ∧ v ≤ 4)
    (hP : ∀ y, P m y = R m y + (if y = v then 2 else 0)) :
    topV P m = max (topV R m) v ∧ P m v ≥ 2 := by
  have h1 := hP 1; have h2 := hP 2; have h3 := hP 3; have h4 := hP 4
  have hv_c : v = 1 ∨ v = 2 ∨ v = 3 ∨ v = 4 := by omega
  rcases hv_c with rfl | rfl | rfl | rfl
  all_goals
    simp at h1 h2 h3 h4
    unfold topV
    rw [h1, h2, h3, h4]
    by_cases c4 : R m 4 > 0 <;> by_cases c3 : R m 3 > 0 <;> by_cases c2 : R m 2 > 0 <;> by_cases c1 : R m 1 > 0 <;> simp_all <;> omega

theorem topV_add2_diff (R P : Prof) (m v1 v2 : Nat) (hv1 : 1 ≤ v1 ∧ v1 ≤ 4) (hv2 : 1 ≤ v2 ∧ v2 ≤ 4)
    (hne : v1 ≠ v2)
    (hP : ∀ y, P m y = R m y + (if y = v1 then 1 else 0) + (if y = v2 then 1 else 0)) :
    topV P m = max (topV R m) (max v1 v2) ∧
    (v1 > v2 → v1 > topV R m → P m v1 = 1 ∧ topV R m ≤ secondV P m ∧ secondV P m < v1) ∧
    (v2 > v1 → v2 > topV R m → P m v2 = 1 ∧ topV R m ≤ secondV P m ∧ secondV P m < v2) ∧
    (v1 = topV R m → P m v1 ≥ 2) ∧
    (v2 = topV R m → P m v2 ≥ 2) := by
  have h1 := hP 1; have h2 := hP 2; have h3 := hP 3; have h4 := hP 4
  have hc1 : v1 = 1 ∨ v1 = 2 ∨ v1 = 3 ∨ v1 = 4 := by omega
  have hc2 : v2 = 1 ∨ v2 = 2 ∨ v2 = 3 ∨ v2 = 4 := by omega
  rcases hc1 with rfl | rfl | rfl | rfl <;> rcases hc2 with rfl | rfl | rfl | rfl
  all_goals first | omega | (
    simp at h1 h2 h3 h4
    unfold topV secondV
    rw [h1, h2, h3, h4]
    by_cases c4 : R m 4 > 0 <;> by_cases c3 : R m 3 > 0 <;> by_cases c2 : R m 2 > 0 <;> by_cases c1 : R m 1 > 0 <;> simp_all <;> omega)

theorem mech_U_eq_uTrue (P : Prof) (m v : Nat) (hg : grid m v) (hp : P m v ≥ 1) :
    let R := rem1 P m v
    U mech28_31 P m v = uTrueOf (topV R 1) (topV R 2) (topV R 3) m v ∧
    (v > topV R m → P m v = 1) ∧
    (v ≤ topV R m → U mech28_31 P m v = 0) := by
  intro R
  have hch_same : ∀ y, P m y = R m y + (if y = v then 1 else 0) := by
    intro y; dsimp only [R, rem1]
    by_cases hy : y = v
    · subst hy; simp; omega
    · simp [hy]
  have hch_oth : ∀ c, c ≠ m → ∀ y, P c y = R c y := by intro c hc y; dsimp only [R, rem1]; simp [hc]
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
  · have hb := topV_eq_of_ch_eq R P 2 (hch_oth 2 (by omega))
    have hg1 := topV_eq_of_ch_eq R P 3 (hch_oth 3 (by omega))
    by_cases hgt : v > topV R 1
    · have h1 := hadd.2.1 hgt; have htop : topV P 1 = v := by omega
      refine ⟨?_, fun _ => h1.1, fun h => by omega⟩
      unfold U mech28_31 uTrueOf; dsimp only; rw [hb, hg1, htop, h1.1, h1.2]
      simp only [hgt, hvpos, and_self, ↓reduceIte]
    · have htop : topV P 1 = topV R 1 := by omega
      by_cases heq : v = topV R 1
      · have hge2 : P 1 v ≠ 1 := by have := hadd.2.2 heq; omega
        have heqU : U mech28_31 P 1 v = 0 := by
          unfold U mech28_31; dsimp only; rw [hb, hg1, htop, ← heq]; simp only [hvpos, hge2, and_self, ↓reduceIte]; omega
        have heqT : uTrueOf (topV R 1) (topV R 2) (topV R 3) 1 v = 0 := by unfold uTrueOf; simp only [hgt, ↓reduceIte]
        exact ⟨by rw [heqU, heqT], fun h => by omega, fun _ => heqU⟩
      · have hne : v ≠ topV P 1 := by omega
        have heqU : U mech28_31 P 1 v = 0 := by
          unfold U mech28_31; dsimp only; rw [hb, hg1]; simp only [hne, h12, h13, false_and, and_false, ↓reduceIte]; omega
        have heqT : uTrueOf (topV R 1) (topV R 2) (topV R 3) 1 v = 0 := by unfold uTrueOf; simp only [hgt, ↓reduceIte]
        exact ⟨by rw [heqU, heqT], fun h => by omega, fun _ => heqU⟩
  · have ha := topV_eq_of_ch_eq R P 1 (hch_oth 1 (by omega))
    have hg1 := topV_eq_of_ch_eq R P 3 (hch_oth 3 (by omega))
    by_cases hgt : v > topV R 2
    · have h1 := hadd.2.1 hgt; have htop : topV P 2 = v := by omega
      refine ⟨?_, fun _ => h1.1, fun h => by omega⟩
      unfold U mech28_31 uTrueOf; dsimp only; rw [ha, hg1, htop, h1.1, h1.2]
      simp only [h21, false_and, hgt, hvpos, and_self, ↓reduceIte]
    · have htop : topV P 2 = topV R 2 := by omega
      by_cases heq : v = topV R 2
      · have hge2 : P 2 v ≠ 1 := by have := hadd.2.2 heq; omega
        have heqU : U mech28_31 P 2 v = 0 := by
          unfold U mech28_31; dsimp only; rw [ha, hg1, htop, ← heq]; simp only [h21, false_and, hvpos, hge2, and_self, ↓reduceIte]; omega
        have heqT : uTrueOf (topV R 1) (topV R 2) (topV R 3) 2 v = 0 := by unfold uTrueOf; simp only [hgt, ↓reduceIte]
        exact ⟨by rw [heqU, heqT], fun h => by omega, fun _ => heqU⟩
      · have hne : v ≠ topV P 2 := by omega
        have heqU : U mech28_31 P 2 v = 0 := by
          unfold U mech28_31; dsimp only; rw [ha, hg1]; simp only [h21, h23, hne, false_and, and_false, ↓reduceIte]; omega
        have heqT : uTrueOf (topV R 1) (topV R 2) (topV R 3) 2 v = 0 := by unfold uTrueOf; simp only [hgt, ↓reduceIte]
        exact ⟨by rw [heqU, heqT], fun h => by omega, fun _ => heqU⟩
  · have ha := topV_eq_of_ch_eq R P 1 (hch_oth 1 (by omega))
    have hb := topV_eq_of_ch_eq R P 2 (hch_oth 2 (by omega))
    by_cases hgt : v > topV R 3
    · have h1 := hadd.2.1 hgt; have htop : topV P 3 = v := by omega
      refine ⟨?_, fun _ => h1.1, fun h => by omega⟩
      unfold U mech28_31 uTrueOf; dsimp only; rw [ha, hb, htop, h1.1, h1.2]
      simp only [h31, h32, false_and, hgt, hvpos, and_self, ↓reduceIte]
    · have htop : topV P 3 = topV R 3 := by omega
      by_cases heq : v = topV R 3
      · have hge2 : P 3 v ≠ 1 := by have := hadd.2.2 heq; omega
        have heqU : U mech28_31 P 3 v = 0 := by
          unfold U mech28_31; dsimp only; rw [ha, hb, htop, ← heq]; simp only [h31, h32, false_and, hvpos, hge2, and_self, ↓reduceIte]; omega
        have heqT : uTrueOf (topV R 1) (topV R 2) (topV R 3) 3 v = 0 := by unfold uTrueOf; simp only [hgt, ↓reduceIte]
        exact ⟨by rw [heqU, heqT], fun h => by omega, fun _ => heqU⟩
      · have hne : v ≠ topV P 3 := by omega
        have heqU : U mech28_31 P 3 v = 0 := by
          unfold U mech28_31; dsimp only; rw [ha, hb]; simp only [h31, h32, hne, false_and, and_false, ↓reduceIte]; omega
        have heqT : uTrueOf (topV R 1) (topV R 2) (topV R 3) 3 v = 0 := by unfold uTrueOf; simp only [hgt, ↓reduceIte]
        exact ⟨by rw [heqU, heqT], fun h => by omega, fun _ => heqU⟩

theorem single_channel_bound (R P' : Prof) (m v m' v' : Nat)
    (hgm : grid m v) (hgm' : grid m' v')
    (hoth : ∀ c, c ≠ m' → topV P' c = topV R c)
    (hopt : (v' = topV P' m' ∧
      ((P' m' v' = 1 ∧ (v', (1 : Int), 1, secondV P' m') ∈ cornerOpts (topV R m')) ∨
       (P' m' v' ≠ 1 ∧ (v', (1 : Int), 2, v') ∈ cornerOpts (topV R m')))) ∨
      v' ≠ topV P' m') :
    covv m' m v * mech28_31.X P' m' v' - mech28_31.Pay P' m' v' ≤
    uTrueOf (topV R 1) (topV R 2) (topV R 3) m v := by
  have haR := topV_le4 R 1; have hbR := topV_le4 R 2; have hgR := topV_le4 R 3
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
        unfold evalCorner at hle; unfold mech28_31 covv; dsimp only at hle ⊢; rw [← hvtop, hb, hg, hc1]
        rcases hmc with rfl | rfl | rfl <;> simp [hvpos] at hle ⊢ <;> omega
      · have hle := corner_le_uTrue haR hbR hgR ⟨hgm.1, hgm.2.1⟩ ⟨hgm.2.2.1, hgm.2.2.2⟩
          hco (mem_cornerOpts_zero _ hbR) (mem_cornerOpts_zero _ hgR)
        unfold evalCorner at hle; unfold mech28_31 covv; dsimp only at hle ⊢; rw [← hvtop, hb, hg]
        rcases hmc with rfl | rfl | rfl <;> simp [hvpos, hc2] at hle ⊢ <;> omega
    · have ha := hoth 1 (by omega); have hg := hoth 3 (by omega)
      rcases hmem with ⟨hc1, hco⟩ | ⟨hc2, hco⟩
      · have hle := corner_le_uTrue haR hbR hgR ⟨hgm.1, hgm.2.1⟩ ⟨hgm.2.2.1, hgm.2.2.2⟩
          (mem_cornerOpts_zero _ haR) hco (mem_cornerOpts_zero _ hgR)
        unfold evalCorner at hle; unfold mech28_31 covv; dsimp only at hle ⊢; rw [← hvtop, ha, hg, hc1]
        rcases hmc with rfl | rfl | rfl <;> simp [hvpos] at hle ⊢ <;> omega
      · have hle := corner_le_uTrue haR hbR hgR ⟨hgm.1, hgm.2.1⟩ ⟨hgm.2.2.1, hgm.2.2.2⟩
          (mem_cornerOpts_zero _ haR) hco (mem_cornerOpts_zero _ hgR)
        unfold evalCorner at hle; unfold mech28_31 covv; dsimp only at hle ⊢; rw [← hvtop, ha, hg]
        rcases hmc with rfl | rfl | rfl <;> simp [hvpos, hc2] at hle ⊢ <;> omega
    · have ha := hoth 1 (by omega); have hb := hoth 2 (by omega)
      rcases hmem with ⟨hc1, hco⟩ | ⟨hc2, hco⟩
      · have hle := corner_le_uTrue haR hbR hgR ⟨hgm.1, hgm.2.1⟩ ⟨hgm.2.2.1, hgm.2.2.2⟩
          (mem_cornerOpts_zero _ haR) (mem_cornerOpts_zero _ hbR) hco
        unfold evalCorner at hle; unfold mech28_31 covv; dsimp only at hle ⊢; rw [← hvtop, ha, hb, hc1]
        rcases hmc with rfl | rfl | rfl <;> simp [hvpos] at hle ⊢ <;> omega
      · have hle := corner_le_uTrue haR hbR hgR ⟨hgm.1, hgm.2.1⟩ ⟨hgm.2.2.1, hgm.2.2.2⟩
          (mem_cornerOpts_zero _ haR) (mem_cornerOpts_zero _ hbR) hco
        unfold evalCorner at hle; unfold mech28_31 covv; dsimp only at hle ⊢; rw [← hvtop, ha, hb]
        rcases hmc with rfl | rfl | rfl <;> simp [hvpos, hc2] at hle ⊢ <;> omega
  · have hm'c : m' = 1 ∨ m' = 2 ∨ m' = 3 := by unfold grid at hgm'; omega
    unfold mech28_31; dsimp only
    rcases hm'c with rfl | rfl | rfl <;> simp [hne] <;> omega

theorem ch_opt_of_add1 (R P' : Prof) (m' v' : Nat) (hv' : 1 ≤ v' ∧ v' ≤ 4)
    (hch : ∀ y, P' m' y = R m' y + (if y = v' then 1 else 0)) :
    (v' = topV P' m' ∧
      ((P' m' v' = 1 ∧ (v', (1 : Int), 1, secondV P' m') ∈ cornerOpts (topV R m')) ∨
       (P' m' v' ≠ 1 ∧ (v', (1 : Int), 2, v') ∈ cornerOpts (topV R m')))) ∨
    v' ≠ topV P' m' := by
  have hadd := topV_add1_same R P' m' v' hv' hch
  have hr := topV_le4 R m'
  by_cases hgt : v' > topV R m'
  · left; refine ⟨by omega, Or.inl ⟨(hadd.2.1 hgt).1, ?_⟩⟩
    rw [(hadd.2.1 hgt).2]; exact mem_cornerOpts_strict_uniq (topV R m') v' (topV R m') hr hv'.2 hgt (by omega) hgt
  · by_cases heq : v' = topV R m'
    · left; refine ⟨by omega, Or.inr ⟨by have := hadd.2.2 heq; omega, ?_⟩⟩
      rw [heq]; exact mem_cornerOpts_tie (topV R m') hr (by omega)
    · right; omega

theorem scale_by_truthful (P : Prof) (m v : Nat) (hg : grid m v) (hp : P m v ≥ 1)
    (mult rhs : Int) (_hm1 : mult ≥ 1)
    (hbound : rhs ≤ mult * uTrueOf (topV (rem1 P m v) 1) (topV (rem1 P m v) 2) (topV (rem1 P m v) 3) m v) :
    mult * U mech28_31 P m v ≥ (P m v : Int) * rhs := by
  have hu := mech_U_eq_uTrue P m v hg hp
  by_cases hgt : v > topV (rem1 P m v) m
  · have hc1 : P m v = 1 := hu.2.1 hgt
    rw [hu.1, hc1]; simp only [Int.ofNat_one, Int.one_mul]; exact hbound
  · have hle : v ≤ topV (rem1 P m v) m := by omega
    have hu0 : U mech28_31 P m v = 0 := hu.2.2 hle
    have hut0 : uTrueOf (topV (rem1 P m v) 1) (topV (rem1 P m v) 2) (topV (rem1 P m v) 3) m v = 0 := by omega
    rw [hut0, Int.mul_zero] at hbound; rw [hu0, Int.mul_zero]
    have hmul := Int.mul_le_mul_of_nonneg_left hbound (by omega : (0 : Int) ≤ (P m v : Int))
    rw [Int.mul_zero] at hmul; exact hmul

theorem two_channel_bound (R P'' : Prof) (m v m1 v1 m2 v2 : Nat)
    (hgm : grid m v) (hg1 : grid m1 v1) (hg2 : grid m2 v2) (hne : m1 ≠ m2)
    (hch1 : ∀ y, P'' m1 y = R m1 y + (if y = v1 then 1 else 0))
    (hch2 : ∀ y, P'' m2 y = R m2 y + (if y = v2 then 1 else 0))
    (hch3 : ∀ c, c ≠ m1 → c ≠ m2 → ∀ y, P'' c y = R c y) :
    (P'' m2 v2 : Int) * (covv m1 m v * mech28_31.X P'' m1 v1 - mech28_31.Pay P'' m1 v1) +
    (P'' m1 v1 : Int) * (covv m2 m v * mech28_31.X P'' m2 v2 - mech28_31.Pay P'' m2 v2) +
    (if m = 3 ∧ m1 = 1 ∧ m2 = 2 then (v : Int) * mech28_31.Y P'' v1 v2 else 0)
    ≤ (P'' m1 v1 : Int) * (P'' m2 v2 : Int) * uTrueOf (topV R 1) (topV R 2) (topV R 3) m v := by
  have haR := topV_le4 R 1; have hbR := topV_le4 R 2; have hgR := topV_le4 R 3
  have hc1_pos : P'' m1 v1 ≥ 1 := by have := hch1 v1; simp at this; omega
  have hc2_pos : P'' m2 v2 ≥ 1 := by have := hch2 v2; simp at this; omega
  have hadd1 := topV_add1_same R P'' m1 v1 ⟨hg1.2.2.1, hg1.2.2.2⟩ hch1
  have hadd2 := topV_add1_same R P'' m2 v2 ⟨hg2.2.2.1, hg2.2.2.2⟩ hch2
  let c1 : Int := (P'' m1 v1 : Int); let c2 : Int := (P'' m2 v2 : Int)
  let A : Int := covv m1 m v * mech28_31.X P'' m1 v1 - mech28_31.Pay P'' m1 v1
  let B : Int := covv m2 m v * mech28_31.X P'' m2 v2 - mech28_31.Pay P'' m2 v2
  let C : Int := if m = 3 ∧ m1 = 1 ∧ m2 = 2 then (v : Int) * mech28_31.Y P'' v1 v2 else 0
  let U0 : Int := uTrueOf (topV R 1) (topV R 2) (topV R 3) m v
  have hU0 : 0 ≤ U0 := uTrue_nonneg haR hbR hgR ⟨hgm.1, hgm.2.1⟩ ⟨hgm.2.2.1, hgm.2.2.2⟩
  by_cases h1top : v1 = topV P'' m1
  · by_cases h2top : v2 = topV P'' m2
    · have hopt1 := ch_opt_of_add1 R P'' m1 v1 ⟨hg1.2.2.1, hg1.2.2.2⟩ hch1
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
          dsimp only [A, B, C, U0]; unfold evalCorner at hle; unfold mech28_31 covv; dsimp only at hle ⊢; rw [← h1top, ← h2top, h3eq]
          rcases hmc with rfl | rfl | rfl <;> (by_cases h1 : P'' 1 v1 = 1 <;> by_cases h2 : P'' 2 v2 = 1 <;> simp [h1, h2, hv1p, hv2p, Int.mul_add] at hle ⊢ <;> omega)
        · have h3eq := topV_eq_of_ch_eq R P'' 2 (hch3 2 (by omega) (by omega))
          have hle := corner_le_uTrue haR hbR hgR ⟨hgm.1, hgm.2.1⟩ ⟨hgm.2.2.1, hgm.2.2.2⟩ ho1_mem (mem_cornerOpts_zero _ hbR) ho2_mem
          dsimp only [A, B, C, U0]; unfold evalCorner at hle; unfold mech28_31 covv; dsimp only at hle ⊢; rw [← h1top, ← h2top, h3eq]
          rcases hmc with rfl | rfl | rfl <;> (by_cases h1 : P'' 1 v1 = 1 <;> by_cases h2 : P'' 3 v2 = 1 <;> simp [h1, h2, hv1p, hv2p, Int.mul_add] at hle ⊢ <;> omega)
        · have h3eq := topV_eq_of_ch_eq R P'' 3 (hch3 3 (by omega) (by omega))
          have hle := corner_le_uTrue haR hbR hgR ⟨hgm.1, hgm.2.1⟩ ⟨hgm.2.2.1, hgm.2.2.2⟩ ho2_mem ho1_mem (mem_cornerOpts_zero _ hgR)
          have hqab_nn : (v : Int) * qab_i v2 v1 (topV R 3) ≥ 0 := Int.mul_nonneg (by omega) (state_local_ok hg2.2.2.2 hg1.2.2.2 hgR).2.2.1
          dsimp only [A, B, C, U0]; unfold evalCorner at hle; unfold mech28_31 covv; dsimp only at hle ⊢; rw [← h1top, ← h2top, h3eq]
          rcases hmc with rfl | rfl | rfl <;> (by_cases h1 : P'' 2 v1 = 1 <;> by_cases h2 : P'' 1 v2 = 1 <;> simp [h1, h2, hv1p, hv2p, Int.mul_add] at hle ⊢ <;> omega)
        · omega
        · have h3eq := topV_eq_of_ch_eq R P'' 1 (hch3 1 (by omega) (by omega))
          have hle := corner_le_uTrue haR hbR hgR ⟨hgm.1, hgm.2.1⟩ ⟨hgm.2.2.1, hgm.2.2.2⟩ (mem_cornerOpts_zero _ haR) ho1_mem ho2_mem
          dsimp only [A, B, C, U0]; unfold evalCorner at hle; unfold mech28_31 covv; dsimp only at hle ⊢; rw [← h1top, ← h2top, h3eq]
          rcases hmc with rfl | rfl | rfl <;> (by_cases h1 : P'' 2 v1 = 1 <;> by_cases h2 : P'' 3 v2 = 1 <;> simp [h1, h2, hv1p, hv2p, Int.mul_add] at hle ⊢ <;> omega)
        · have h3eq := topV_eq_of_ch_eq R P'' 2 (hch3 2 (by omega) (by omega))
          have hle := corner_le_uTrue haR hbR hgR ⟨hgm.1, hgm.2.1⟩ ⟨hgm.2.2.1, hgm.2.2.2⟩ ho2_mem (mem_cornerOpts_zero _ hbR) ho1_mem
          dsimp only [A, B, C, U0]; unfold evalCorner at hle; unfold mech28_31 covv; dsimp only at hle ⊢; rw [← h1top, ← h2top, h3eq]
          rcases hmc with rfl | rfl | rfl <;> (by_cases h1 : P'' 3 v1 = 1 <;> by_cases h2 : P'' 1 v2 = 1 <;> simp [h1, h2, hv1p, hv2p, Int.mul_add] at hle ⊢ <;> omega)
        · have h3eq := topV_eq_of_ch_eq R P'' 1 (hch3 1 (by omega) (by omega))
          have hle := corner_le_uTrue haR hbR hgR ⟨hgm.1, hgm.2.1⟩ ⟨hgm.2.2.1, hgm.2.2.2⟩ (mem_cornerOpts_zero _ haR) ho2_mem ho1_mem
          dsimp only [A, B, C, U0]; unfold evalCorner at hle; unfold mech28_31 covv; dsimp only at hle ⊢; rw [← h1top, ← h2top, h3eq]
          rcases hmc with rfl | rfl | rfl <;> (by_cases h1 : P'' 3 v1 = 1 <;> by_cases h2 : P'' 2 v2 = 1 <;> simp [h1, h2, hv1p, hv2p, Int.mul_add] at hle ⊢ <;> omega)
        · omega
      have mk_h10 : topV P'' m2 = topV R m2 → A ≤ U0 := fun h2eq =>
        single_channel_bound R P'' m v m1 v1 hgm hg1
          (fun c hc => if h2 : c = m2 then (by rw [h2]; exact h2eq) else topV_eq_of_ch_eq R P'' c (hch3 c hc h2)) hopt1
      have mk_h01 : topV P'' m1 = topV R m1 → B ≤ U0 := fun h1eq =>
        single_channel_bound R P'' m v m2 v2 hgm hg2
          (fun c hc => if h1 : c = m1 then (by rw [h1]; exact h1eq) else topV_eq_of_ch_eq R P'' c (hch3 c h1 hc)) hopt2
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
          have hmul : (c2 - 1) * A + 1 * (A + B + C) = c2 * A + B + C := by rw [Int.sub_mul]; omega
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
          have hmul : (c1 - 1) * B + 1 * (A + B + C) = A + c1 * B + C := by rw [Int.sub_mul]; omega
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
          have h10 : A ≤ U0 := mk_h10 (by omega); have h01 : B ≤ U0 := mk_h01 (by omega)
          have hcube := multilinear_cube_le_of_corners 0 A B 0 C U0 1 c1 1 c2 0 1
            (by omega) (by dsimp only [c1]; omega) (by omega) (by dsimp only [c2]; omega)
            (by omega) (by omega)
            (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
          simp only [Int.mul_zero, Int.one_mul, Int.mul_one, Int.zero_add, Int.add_zero] at hcube
          change c2 * A + c1 * B + C ≤ c1 * c2 * U0
          have : c1 * B = B * c1 := Int.mul_comm c1 B
          omega
    · have hB0 : B = 0 := by
        have hm2c : m2 = 1 ∨ m2 = 2 ∨ m2 = 3 := by unfold grid at hg2; omega
        dsimp only [B]; unfold mech28_31; dsimp only; rcases hm2c with rfl | rfl | rfl <;> simp [h2top]
      have hC0 : C = 0 := by
        dsimp only [C]; split
        · rename_i h; rcases h with ⟨_, rfl, rfl⟩; unfold mech28_31; dsimp only; simp [h2top]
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
  · have hA0 : A = 0 := by
      have hm1c : m1 = 1 ∨ m1 = 2 ∨ m1 = 3 := by unfold grid at hg1; omega
      dsimp only [A]; unfold mech28_31; dsimp only; rcases hm1c with rfl | rfl | rfl <;> simp [h1top]
    have hC0 : C = 0 := by
      dsimp only [C]; split
      · rename_i h; rcases h with ⟨_, rfl, rfl⟩; unfold mech28_31; dsimp only; simp [h1top]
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

theorem dev1_eq (P P' : Prof) (m v m' v' : Nat) (hp : P m v ≥ 1) (hdev : IsDev1 P m v m' v' P') (x y : Nat) :
    P' x y = rem1 P m v x y + ind m' v' x y := by
  have h := hdev x y; unfold rem1 ind at h ⊢
  by_cases h1 : x = m ∧ y = v
  · rcases h1 with ⟨rfl, rfl⟩; simp only [and_self, ↓reduceIte] at h ⊢; omega
  · simp only [h1, ↓reduceIte] at h ⊢; omega

theorem dev2_eq (P P'' : Prof) (m v m1 v1 m2 v2 : Nat) (hp : P m v ≥ 1)
    (hdev : IsDev2 P m v m1 v1 m2 v2 P'') (x y : Nat) :
    P'' x y = rem1 P m v x y + ind m1 v1 x y + ind m2 v2 x y := by
  have h := hdev x y; unfold rem1 ind at h ⊢
  by_cases h1 : x = m ∧ y = v
  · rcases h1 with ⟨rfl, rfl⟩; simp only [and_self, ↓reduceIte] at h ⊢; omega
  · simp only [h1, ↓reduceIte] at h ⊢; omega

theorem ind_same_ch (m v y : Nat) : ind m v m y = (if y = v then 1 else 0) := by
  unfold ind
  by_cases h : y = v
  · subst h; simp
  · simp [h]

theorem ind_diff_ch (m v c y : Nat) (hc : c ≠ m) : ind m v c y = 0 := by unfold ind; simp [hc]

theorem mech28_31_axioms : Axioms mech28_31 where
  hD := by decide
  supp := by
    intro P m v h0
    have hbad : ∀ c, m = c → v = topV P c → topV P c > 0 → False := by
      intro c hc hv hpos; subst hc; have := topV_pos_mem P m hpos; rw [← hv] at this; omega
    unfold mech28_31; dsimp only; constructor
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
    intro P a b h0; unfold mech28_31; dsimp only; split
    · rename_i h; rcases h with ⟨rfl, rfl, ha, hb⟩
      rcases h0 with h1 | h2
      · have := topV_pos_mem P 1 ha; omega
      · have := topV_pos_mem P 2 hb; omega
    · rfl
  xnn := by
    intro P m v; have hloc := state_local_ok (topV_le4 P 1) (topV_le4 P 2) (topV_le4 P 3)
    unfold mech28_31; dsimp only; repeat' split <;> omega
  ynn := by
    intro P a b; have hloc := state_local_ok (topV_le4 P 1) (topV_le4 P 2) (topV_le4 P 3)
    unfold mech28_31; dsimp only; split <;> omega
  feas := by
    intro P; have hloc := state_local_ok (topV_le4 P 1) (topV_le4 P 2) (topV_le4 P 3)
    rw [mech_sumX1, mech_sumX2, mech_sumX3, mech_sumY]; dsimp only [mech28_31]; omega
  yA := by
    intro P a; have hloc := state_local_ok (topV_le4 P 1) (topV_le4 P 2) (topV_le4 P 3)
    have hz := zero_support_facts (topV_le4 P 1) (topV_le4 P 2) (topV_le4 P 3)
    have hb := topV_le4 P 2; unfold sumV mech28_31; dsimp only
    by_cases ha : a = topV P 1 ∧ topV P 1 > 0
    · have hcb : topV P 2 = 0 ∨ topV P 2 = 1 ∨ topV P 2 = 2 ∨ topV P 2 = 3 ∨ topV P 2 = 4 := by omega
      rcases hcb with h | h | h | h | h
      · have h0 := hz.2.1 h; rw [h] at h0 hloc ⊢; simp [ha.1, ha.2]; omega
      · rw [h] at hloc ⊢; simp [ha.1, ha.2]; omega
      · rw [h] at hloc ⊢; simp [ha.1, ha.2]; omega
      · rw [h] at hloc ⊢; simp [ha.1, ha.2]; omega
      · rw [h] at hloc ⊢; simp [ha.1, ha.2]; omega
    · simp only [ha]; omega
  yB := by
    intro P b; have hloc := state_local_ok (topV_le4 P 1) (topV_le4 P 2) (topV_le4 P 3)
    have hz := zero_support_facts (topV_le4 P 1) (topV_le4 P 2) (topV_le4 P 3)
    have ha := topV_le4 P 1; unfold sumV mech28_31; dsimp only
    by_cases hb : b = topV P 2 ∧ topV P 2 > 0
    · have hca : topV P 1 = 0 ∨ topV P 1 = 1 ∨ topV P 1 = 2 ∨ topV P 1 = 3 ∨ topV P 1 = 4 := by omega
      rcases hca with h | h | h | h | h
      · have h0 := hz.1 h; rw [h] at h0 hloc ⊢; simp [hb.1, hb.2]; omega
      · rw [h] at hloc ⊢; simp [hb.1, hb.2]; omega
      · rw [h] at hloc ⊢; simp [hb.1, hb.2]; omega
      · rw [h] at hloc ⊢; simp [hb.1, hb.2]; omega
      · rw [h] at hloc ⊢; simp [hb.1, hb.2]; omega
    · simp only [hb, and_false, ↓reduceIte]; omega
  npt := by
    intro P m v; have hloc := state_local_ok (topV_le4 P 1) (topV_le4 P 2) (topV_le4 P 3)
    have hni := state_npt_ir_ok (topV_le4 P 1) (topV_le4 P 2) (topV_le4 P 3)
    unfold mech28_31; dsimp only; repeat' split
    · exact (hni.1 (secondV P 1) (secondV_le_topV P 1) (by omega)).1
    · exact Int.mul_nonneg (by omega) (by omega)
    · exact (hni.2.1 (secondV P 2) (secondV_le_topV P 2) (by omega)).1
    · exact Int.mul_nonneg (by omega) (by omega)
    · exact (hni.2.2 (secondV P 3) (secondV_le_topV P 3) (by omega)).1
    · exact Int.mul_nonneg (by omega) (by omega)
    · omega
  ir := by
    intro P m v; have hni := state_npt_ir_ok (topV_le4 P 1) (topV_le4 P 2) (topV_le4 P 3)
    unfold mech28_31; dsimp only
    by_cases h1 : m = 1 ∧ v = topV P 1 ∧ topV P 1 > 0
    · simp only [h1, and_self, ↓reduceIte]; split
      · exact (hni.1 (secondV P 1) (secondV_le_topV P 1) h1.2.2).2
      · omega
    · by_cases h2 : m = 2 ∧ v = topV P 2 ∧ topV P 2 > 0
      · have h21 : (2 : Nat) ≠ 1 := by decide
        simp only [h2, h21, false_and, and_self, ↓reduceIte]; split
        · exact (hni.2.1 (secondV P 2) (secondV_le_topV P 2) h2.2.2).2
        · omega
      · by_cases h3 : m = 3 ∧ v = topV P 3 ∧ topV P 3 > 0
        · have h31 : (3 : Nat) ≠ 1 := by decide
          have h32 : (3 : Nat) ≠ 2 := by decide
          simp only [h3, h31, h32, false_and, and_self, ↓reduceIte]; split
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
    have hnn := uTrue_nonneg (topV_le4 R 1) (topV_le4 R 2) (topV_le4 R 3) ⟨hgm.1, hgm.2.1⟩ ⟨hgm.2.2.1, hgm.2.2.2⟩
    have hsc : covv m' m v * mech28_31.X P' m' v' - mech28_31.Pay P' m' v' ≤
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
      have hr := topV_le4 R m1
      by_cases hgt : v1 > topV R m1
      · left; refine ⟨by omega, Or.inr ⟨by omega, mem_cornerOpts_strict_tie (topV R m1) v1 hr hg1.2.2.2 hgt⟩⟩
      · by_cases heq : v1 = topV R m1
        · left; refine ⟨by omega, Or.inr ⟨by omega, by rw [heq]; exact mem_cornerOpts_tie (topV R m1) hr (by have := hg1.2.2.1; omega)⟩⟩
        · right; omega
    have h1 := single_channel_bound R P'' m v m1 v1 hgm hg1 hoth hopt
    have hnn := uTrue_nonneg (topV_le4 R 1) (topV_le4 R 2) (topV_le4 R 3) ⟨hgm.1, hgm.2.1⟩ ⟨hgm.2.2.1, hgm.2.2.2⟩
    have hsc : 2 * covv m1 m v * mech28_31.X P'' m1 v1 - 2 * mech28_31.Pay P'' m1 v1 ≤
               (P'' m1 v1 : Int) * uTrueOf (topV R 1) (topV R 2) (topV R 3) m v := by
      have h2 := Int.mul_le_mul_of_nonneg_left h1 (by omega : (0 : Int) ≤ 2)
      have hm := Int.mul_le_mul_of_nonneg_right (show (2 : Int) ≤ (P'' m1 v1 : Int) by omega) hnn
      have heq : 2 * covv m1 m v * mech28_31.X P'' m1 v1 - 2 * mech28_31.Pay P'' m1 v1 =
                 2 * (covv m1 m v * mech28_31.X P'' m1 v1 - mech28_31.Pay P'' m1 v1) := by rw [Int.mul_sub, Int.mul_assoc]
      omega
    exact scale_by_truthful P m v hgm hp (P'' m1 v1 : Int) _ (by omega) hsc
  fnpDiff := by
    intro P P'' m v m1 v1 m2 v2 hgm hg1 hg2 hp hne hdev
    let R := rem1 P m v
    by_cases hm_eq : m1 = m2
    · subst hm_eq
      have hv_ne : v1 ≠ v2 := fun h => hne ⟨rfl, h⟩
      have hch : ∀ y, P'' m1 y = R m1 y + (if y = v1 then 1 else 0) + (if y = v2 then 1 else 0) := fun y => by
        rw [dev2_eq P P'' m v m1 v1 m1 v2 hp hdev m1 y, ind_same_ch, ind_same_ch]
      have hoth : ∀ c, c ≠ m1 → topV P'' c = topV R c := fun c hc =>
        topV_eq_of_ch_eq R P'' c (fun y => by dsimp only [R]; rw [dev2_eq P P'' m v m1 v1 m1 v2 hp hdev c y, ind_diff_ch m1 v1 c y hc, ind_diff_ch m1 v2 c y hc]; omega)
      have hadd := topV_add2_diff R P'' m1 v1 v2 ⟨hg1.2.2.1, hg1.2.2.2⟩ ⟨hg2.2.2.1, hg2.2.2.2⟩ hv_ne hch
      have hc1 : P'' m1 v1 ≥ 1 := by have := hch v1; simp [hv_ne] at this; omega
      have hc2 : P'' m1 v2 ≥ 1 := by have := hch v2; simp [Ne.symm hv_ne] at this; omega
      have hnn := uTrue_nonneg (topV_le4 R 1) (topV_le4 R 2) (topV_le4 R 3) ⟨hgm.1, hgm.2.1⟩ ⟨hgm.2.2.1, hgm.2.2.2⟩
      have hr := topV_le4 R m1
      have hif0 : (if m = 3 ∧ m1 = 1 ∧ m1 = 2 then (v : Int) * mech28_31.Y P'' v1 v2 else 0) = 0 := by split <;> omega
      have hbound :
          (P'' m1 v2 : Int) * covv m1 m v * mech28_31.X P'' m1 v1 +
          (P'' m1 v1 : Int) * covv m1 m v * mech28_31.X P'' m1 v2 +
          (if m = 3 ∧ m1 = 1 ∧ m1 = 2 then (v : Int) * mech28_31.Y P'' v1 v2 else 0) -
          ((P'' m1 v2 : Int) * mech28_31.Pay P'' m1 v1 + (P'' m1 v1 : Int) * mech28_31.Pay P'' m1 v2) ≤
          ((P'' m1 v1 : Int) * (P'' m1 v2 : Int)) * uTrueOf (topV R 1) (topV R 2) (topV R 3) m v := by
        rw [hif0]
        by_cases h1t : v1 = topV P'' m1
        · have h2nt : v2 ≠ topV P'' m1 := by omega
          have hx2 : mech28_31.X P'' m1 v2 = 0 ∧ mech28_31.Pay P'' m1 v2 = 0 := by
            have hm1c : m1 = 1 ∨ m1 = 2 ∨ m1 = 3 := by unfold grid at hg1; omega
            unfold mech28_31; dsimp only; rcases hm1c with rfl | rfl | rfl <;> simp [h2nt]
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
          have heqL : (P'' m1 v2 : Int) * covv m1 m v * mech28_31.X P'' m1 v1 + (P'' m1 v1 : Int) * covv m1 m v * 0 + 0 -
              ((P'' m1 v2 : Int) * mech28_31.Pay P'' m1 v1 + (P'' m1 v1 : Int) * 0) =
              (P'' m1 v2 : Int) * (covv m1 m v * mech28_31.X P'' m1 v1 - mech28_31.Pay P'' m1 v1) := by
            rw [Int.mul_sub, Int.mul_assoc]; simp only [Int.mul_zero, Int.add_zero]
          rw [heqL]; exact Int.le_trans hmul hsc2
        · have hx1 : mech28_31.X P'' m1 v1 = 0 ∧ mech28_31.Pay P'' m1 v1 = 0 := by
            have hm1c : m1 = 1 ∨ m1 = 2 ∨ m1 = 3 := by unfold grid at hg1; omega
            unfold mech28_31; dsimp only; rcases hm1c with rfl | rfl | rfl <;> simp [h1t]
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
          have heqL : (P'' m1 v2 : Int) * covv m1 m v * 0 + (P'' m1 v1 : Int) * covv m1 m v * mech28_31.X P'' m1 v2 + 0 -
              ((P'' m1 v2 : Int) * 0 + (P'' m1 v1 : Int) * mech28_31.Pay P'' m1 v2) =
              (P'' m1 v1 : Int) * (covv m1 m v * mech28_31.X P'' m1 v2 - mech28_31.Pay P'' m1 v2) := by
            simp only [Int.mul_zero, Int.zero_add, Int.add_zero]; rw [Int.mul_sub, Int.mul_assoc]
          rw [heqL]; exact Int.le_trans hmul hsc2
      have hmul_pos : (P'' m1 v1 : Int) * (P'' m1 v2 : Int) ≥ 1 := by
        have := Int.mul_le_mul_of_nonneg_left (show (1 : Int) ≤ (P'' m1 v2 : Int) by omega) (by omega : (0 : Int) ≤ (P'' m1 v1 : Int)); omega
      have hres := scale_by_truthful P m v hgm hp ((P'' m1 v1 : Int) * (P'' m1 v2 : Int)) _ hmul_pos hbound
      rw [Int.mul_assoc] at hres ⊢; exact hres
    · have hch1 : ∀ y, P'' m1 y = R m1 y + (if y = v1 then 1 else 0) := fun y => by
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
          (P'' m2 v2 : Int) * covv m1 m v * mech28_31.X P'' m1 v1 +
          (P'' m1 v1 : Int) * covv m2 m v * mech28_31.X P'' m2 v2 +
          (if m = 3 ∧ m1 = 1 ∧ m2 = 2 then (v : Int) * mech28_31.Y P'' v1 v2 else 0) -
          ((P'' m2 v2 : Int) * mech28_31.Pay P'' m1 v1 + (P'' m1 v1 : Int) * mech28_31.Pay P'' m2 v2) =
          (P'' m2 v2 : Int) * (covv m1 m v * mech28_31.X P'' m1 v1 - mech28_31.Pay P'' m1 v1) +
          (P'' m1 v1 : Int) * (covv m2 m v * mech28_31.X P'' m2 v2 - mech28_31.Pay P'' m2 v2) +
          (if m = 3 ∧ m1 = 1 ∧ m2 = 2 then (v : Int) * mech28_31.Y P'' v1 v2 else 0) := by
        rw [Int.mul_sub, Int.mul_sub, Int.mul_assoc, Int.mul_assoc]; omega
      rw [heqR]
      have hres := scale_by_truthful P m v hgm hp ((P'' m1 v1 : Int) * (P'' m2 v2 : Int)) _ hmul_pos htb
      simpa only [Int.mul_assoc] using hres

/-- Universal lower bound: `mech28_31` achieves efficiency >= 28/31 on EVERY profile `P` (all sizes n >= 1)! -/
theorem lb_half :
    Axioms mech28_31 ∧
    (∀ P : Prof, 1 ≤ size P → 31 * W mech28_31 P ≥ 28 * opt P * mech28_31.D) := by
  refine ⟨mech28_31_axioms, fun P hsz => ?_⟩
  have hloc := state_local_ok (topV_le4 P 1) (topV_le4 P 2) (topV_le4 P 3)
  rw [mech_W_eq, opt_eq_optM2]
  dsimp only [mech28_31]
  rcases hloc.2.2.2.2.2 with h0 | hok
  · exfalso
    unfold optM2 at h0
    have ha : topV P 1 = 0 := by split at h0 <;> omega
    have hb : topV P 2 = 0 := by split at h0 <;> omega
    have hg : topV P 3 = 0 := by split at h0 <;> omega
    have hz : ∀ c v, 1 ≤ v → v ≤ 4 → topV P c = 0 → P c v = 0 := by
      intro c v h1 h4 ht
      by_cases hp : P c v > 0
      · have := topV_ge_of_pos P c v h1 h4 hp; omega
      · omega
    have h11 := hz 1 1 (by omega) (by omega) ha; have h12 := hz 1 2 (by omega) (by omega) ha
    have h13 := hz 1 3 (by omega) (by omega) ha; have h14 := hz 1 4 (by omega) (by omega) ha
    have h21 := hz 2 1 (by omega) (by omega) hb; have h22 := hz 2 2 (by omega) (by omega) hb
    have h23 := hz 2 3 (by omega) (by omega) hb; have h24 := hz 2 4 (by omega) (by omega) hb
    have h31 := hz 3 1 (by omega) (by omega) hg; have h32 := hz 3 2 (by omega) (by omega) hg
    have h33 := hz 3 3 (by omega) (by omega) hg; have h34 := hz 3 4 (by omega) (by omega) hg
    unfold size at hsz; omega
  · exact hok

-- ============================================================================
-- 5. UNIFIED V = 4 PINCH THEOREM: ONE `RandMech`, ONE `Axioms`, BOTH HALVES SEALED
-- ============================================================================

theorem pinch_28_31 :
    (Axioms mech28_31 ∧ (∀ P : Prof, 1 ≤ size P → 31 * W mech28_31 P ≥ 28 * opt P * mech28_31.D)) ∧
    (∀ N : Nat, N ≥ 3 → ∀ M : RandMech, Axioms M →
      ∃ P : Prof, 2 ≤ size P ∧ size P ≤ N ∧ EffLeU M N P) ∧
    (∀ epsNum epsDen : Int, epsNum > 0 → epsDen > 0 →
      ∃ N : Nat, N ≥ 3 ∧ ∀ M : RandMech, Axioms M →
        ∃ P : Prof, 2 ≤ size P ∧ size P ≤ N ∧
          (31 * epsDen) * W M P ≤ (28 * epsDen + 31 * epsNum) * opt P * M.D) :=
  ⟨lb_half, fun N hN M hM => ub_half M hM N hN, ub_limit⟩


-- ============================================================================
-- 6. SHARED `FullMechanism` OVER `BidList` (n >= 2, V = {1, 2, 3, 4})
--    Explicitly declares m = 2, V = {1, 2, 3, 4}, randomized allocations in [0, 1],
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

/-- Valid finite profile of `n >= 2` single-minded bidders over `{A, B, AB} × {1, 2, 3, 4}`. -/
def validBidList (bs : BidList) : Prop :=
  bs.length ≥ 2 ∧ ∀ b ∈ bs, 1 ≤ b.2 ∧ b.2 ≤ 4

/-- Exact multiplicity histogram `BidList → Prof` mapping arbitrary bid lists into channel-value counts. -/
def countBids (bs : BidList) : Prof :=
  fun m v => (bs.filter (fun b => decide (chOf b.1 = m ∧ b.2 = v))).length

/-- Canonical list realization `Prof → BidList` (exact right-inverse of `countBids`). -/
def toBidList (P : Prof) : BidList :=
  List.replicate (P 1 1) (Bundle.A, 1) ++
  List.replicate (P 1 2) (Bundle.A, 2) ++
  List.replicate (P 1 3) (Bundle.A, 3) ++
  List.replicate (P 1 4) (Bundle.A, 4) ++
  List.replicate (P 2 1) (Bundle.B, 1) ++
  List.replicate (P 2 2) (Bundle.B, 2) ++
  List.replicate (P 2 3) (Bundle.B, 3) ++
  List.replicate (P 2 4) (Bundle.B, 4) ++
  List.replicate (P 3 1) (Bundle.AB, 1) ++
  List.replicate (P 3 2) (Bundle.AB, 2) ++
  List.replicate (P 3 3) (Bundle.AB, 3) ++
  List.replicate (P 3 4) (Bundle.AB, 4)

theorem filter_replicate_eq {α : Type} (p : α → Bool) (n : Nat) (x : α) :
    (List.replicate n x).filter p = if p x then List.replicate n x else [] := by
  induction n with
  | zero => simp
  | succ k ih =>
    simp only [List.replicate_succ, List.filter_cons]
    by_cases h : p x = true
    · simp [h, ih]
    · simp [h, ih]

theorem countBids_toBidList (P : Prof) (m v : Nat) (hm : 1 ≤ m ∧ m ≤ 3) (hv : 1 ≤ v ∧ v ≤ 4) :
    countBids (toBidList P) m v = P m v := by
  unfold countBids toBidList
  simp only [List.filter_append, List.length_append, filter_replicate_eq, chOf]
  have hmc : m = 1 ∨ m = 2 ∨ m = 3 := by omega
  have hvc : v = 1 ∨ v = 2 ∨ v = 3 ∨ v = 4 := by omega
  rcases hmc with rfl | rfl | rfl <;> rcases hvc with rfl | rfl | rfl | rfl <;> simp

theorem length_toBidList (P : Prof) : (toBidList P).length = size P := by
  unfold toBidList size
  simp only [List.length_append, List.length_replicate]

theorem validBidList_toBidList (P : Prof) (hsz : size P ≥ 2) : validBidList (toBidList P) := by
  refine ⟨by rw [length_toBidList]; exact hsz, fun b hb => ?_⟩
  unfold toBidList at hb
  simp only [List.mem_append, List.mem_replicate] at hb
  rcases hb with ((((((((((⟨_, rfl⟩ | ⟨_, rfl⟩) | ⟨_, rfl⟩) | ⟨_, rfl⟩) | ⟨_, rfl⟩) | ⟨_, rfl⟩) | ⟨_, rfl⟩) | ⟨_, rfl⟩) | ⟨_, rfl⟩) | ⟨_, rfl⟩) | ⟨_, rfl⟩) | ⟨_, rfl⟩ <;> omega

theorem size_countBids_eq_length (bs : BidList) (hval : ∀ b ∈ bs, 1 ≤ b.2 ∧ b.2 ≤ 4) :
    size (countBids bs) = bs.length := by
  induction bs with
  | nil => unfold size countBids; rfl
  | cons b rest ih =>
    have hb := hval b List.mem_cons_self
    have hr := ih (fun x hx => hval x (List.mem_cons_of_mem _ hx))
    unfold size countBids at hr ⊢
    simp only [List.filter_cons, List.length_cons]
    rcases b with ⟨knd, val⟩
    have hv : val = 1 ∨ val = 2 ∨ val = 3 ∨ val = 4 := by omega
    cases knd <;> rcases hv with rfl | rfl | rfl | rfl <;> (simp [chOf] at hr ⊢; omega)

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
    (∀ m v, 1 ≤ m → m ≤ 3 → 1 ≤ v → v ≤ 4 → countBids bs1 m v = countBids bs2 m v) →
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

/-- Universal No Positive Transfers (NPT). -/
def IsNPT (M : FullMechanism) : Prop :=
  ∀ bs m v, 0 ≤ M.Pay bs m v

/-- Universal Individual Rationality (IR). -/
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

/-- Exact finite-N Farkas ceiling numerator & denominator: `U_4(N) = (47 + 112 * 2^(N-3)) / (44 + 124 * 2^(N-3))`. -/
def U_num (N : Nat) : Int := 47 + 112 * (2 ^ (N - 3) : Int)
def U_den (N : Nat) : Int := 44 + 124 * (2 ^ (N - 3) : Int)

theorem finite_N_values_explicit :
    U_num 3 = 159 ∧ U_den 3 = 168 ∧
    U_num 4 = 271 ∧ U_den 4 = 292 ∧
    U_num 5 = 495 ∧ U_den 5 = 540 ∧
    159 * 31 > 28 * 168 ∧
    271 * 31 > 28 * 292 := by
  decide

/-- The frozen 125-state D = 62 lottery instantiated as a `FullMechanism` over arbitrary `BidList`. -/
def d62FullMech : FullMechanism where
  D   := mech28_31.D
  hD  := mech28_31_axioms.hD
  X   := fun bs m v => mech28_31.X (countBids bs) m v
  Pay := fun bs m v => mech28_31.Pay (countBids bs) m v
  Y   := fun bs a b => mech28_31.Y (countBids bs) a b

theorem mech28_31_depends_only_grid (P1 P2 : Prof)
    (heq : ∀ m v, 1 ≤ m → m ≤ 3 → 1 ≤ v → v ≤ 4 → P1 m v = P2 m v) :
    (∀ m v, mech28_31.X P1 m v = mech28_31.X P2 m v ∧ mech28_31.Pay P1 m v = mech28_31.Pay P2 m v) ∧
    (∀ a b, mech28_31.Y P1 a b = mech28_31.Y P2 a b) := by
  have ht : ∀ c, 1 ≤ c → c ≤ 3 → topV P1 c = topV P2 c := fun c hc1 hc3 => by
    unfold topV
    rw [heq c 4 hc1 hc3 (by omega) (by omega), heq c 3 hc1 hc3 (by omega) (by omega),
        heq c 2 hc1 hc3 (by omega) (by omega), heq c 1 hc1 hc3 (by omega) (by omega)]
  have hs : ∀ c, 1 ≤ c → c ≤ 3 → secondV P1 c = secondV P2 c := fun c hc1 hc3 => by
    unfold secondV
    rw [heq c 4 hc1 hc3 (by omega) (by omega), heq c 3 hc1 hc3 (by omega) (by omega),
        heq c 2 hc1 hc3 (by omega) (by omega), heq c 1 hc1 hc3 (by omega) (by omega)]
  have ht1 := ht 1 (by omega) (by omega); have ht2 := ht 2 (by omega) (by omega); have ht3 := ht 3 (by omega) (by omega)
  have hs1 := hs 1 (by omega) (by omega); have hs2 := hs 2 (by omega) (by omega); have hs3 := hs 3 (by omega) (by omega)
  have hp1 : ∀ v, 1 ≤ v → v ≤ 4 → P1 1 v = P2 1 v := fun v h1 h4 => heq 1 v (by omega) (by omega) h1 h4
  have hp2 : ∀ v, 1 ≤ v → v ≤ 4 → P1 2 v = P2 2 v := fun v h1 h4 => heq 2 v (by omega) (by omega) h1 h4
  have hp3 : ∀ v, 1 ≤ v → v ≤ 4 → P1 3 v = P2 3 v := fun v h1 h4 => heq 3 v (by omega) (by omega) h1 h4
  have h1 := topV_le4 P2 1; have h2 := topV_le4 P2 2; have h3 := topV_le4 P2 3
  refine ⟨fun m v => ?_, fun a b => ?_⟩
  · unfold mech28_31; dsimp only; rw [ht1, ht2, ht3, hs1, hs2, hs3]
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
  · unfold mech28_31; dsimp only; rw [ht1, ht2, ht3]

theorem d62_mech_universal_sound :
    IsSym d62FullMech ∧
    IsFeas d62FullMech ∧
    IsNPT d62FullMech ∧
    IsIR d62FullMech ∧
    IsDSIC d62FullMech ∧
    IsFNP d62FullMech ∧
    (∀ bs : BidList, validBidList bs →
      31 * W_full d62FullMech bs ≥ 28 * opt_full bs * d62FullMech.D) := by
  have hA := mech28_31_axioms
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro bs1 bs2 heq; exact mech28_31_depends_only_grid (countBids bs1) (countBids bs2) heq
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

def fullToRand (M : FullMechanism) : RandMech where
  D   := M.D
  X   := fun P m v => M.X (toBidList P) m v
  Pay := fun P m v => M.Pay (toBidList P) m v
  Y   := fun P a b => M.Y (toBidList P) a b

theorem countBids_toBidList_zero_offgrid (P : Prof) (m v : Nat)
    (hoff : ¬(1 ≤ m ∧ m ≤ 3 ∧ 1 ≤ v ∧ v ≤ 4)) :
    countBids (toBidList P) m v = 0 := by
  unfold countBids toBidList
  simp only [List.filter_append, List.length_append, filter_replicate_eq, chOf]
  have hbad : ∀ c w, (1 ≤ c ∧ c ≤ 3 ∧ 1 ≤ w ∧ w ≤ 4) → ¬(c = m ∧ w = v) := by
    intro c w hcw ⟨rfl, rfl⟩; exact hoff hcw
  simp [hbad 1 1 (by omega), hbad 1 2 (by omega), hbad 1 3 (by omega), hbad 1 4 (by omega),
        hbad 2 1 (by omega), hbad 2 2 (by omega), hbad 2 3 (by omega), hbad 2 4 (by omega),
        hbad 3 1 (by omega), hbad 3 2 (by omega), hbad 3 3 (by omega), hbad 3 4 (by omega)]

theorem fullToRand_axioms (M : FullMechanism)
    (hfeas : IsFeas M) (hnpt : IsNPT M) (hir : IsIR M) (hdsic : IsDSIC M) (hfnp : IsFNP M) :
    Axioms (fullToRand M) where
  hD := M.hD
  supp := by
    intro P m v h0
    by_cases hg : 1 ≤ m ∧ m ≤ 3 ∧ 1 ≤ v ∧ v ≤ 4
    · exact hfeas.1 (toBidList P) m v (by rw [countBids_toBidList P m v ⟨hg.1, hg.2.1⟩ ⟨hg.2.2.1, hg.2.2.2⟩]; exact h0)
    · exact hfeas.1 (toBidList P) m v (countBids_toBidList_zero_offgrid P m v hg)
  ysupp := by
    intro P a b h0
    have hz1 : ∀ x, P 1 x = 0 → countBids (toBidList P) 1 x = 0 := by
      intro x hx
      by_cases hx4 : 1 ≤ x ∧ x ≤ 4
      · rw [countBids_toBidList P 1 x ⟨by omega, by omega⟩ hx4]; exact hx
      · exact countBids_toBidList_zero_offgrid P 1 x (by omega)
    have hz2 : ∀ y, P 2 y = 0 → countBids (toBidList P) 2 y = 0 := by
      intro y hy
      by_cases hy4 : 1 ≤ y ∧ y ≤ 4
      · rw [countBids_toBidList P 2 y ⟨by omega, by omega⟩ hy4]; exact hy
      · exact countBids_toBidList_zero_offgrid P 2 y (by omega)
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
      by_cases hxy : 1 ≤ x ∧ x ≤ 3 ∧ 1 ≤ y ∧ y ≤ 4
      · rw [countBids_toBidList P x y ⟨hxy.1, hxy.2.1⟩ ⟨hxy.2.2.1, hxy.2.2.2⟩,
            countBids_toBidList P' x y ⟨hxy.1, hxy.2.1⟩ ⟨hxy.2.2.1, hxy.2.2.2⟩]
        exact hdev x y
      · have hi1 : ind m v x y = 0 := by unfold ind; unfold grid at hgm; split <;> omega
        have hi2 : ind m' v' x y = 0 := by unfold ind; unfold grid at hgm'; split <;> omega
        rw [countBids_toBidList_zero_offgrid P x y hxy, countBids_toBidList_zero_offgrid P' x y hxy, hi1, hi2]
    have hres := hdsic (toBidList P) (toBidList P') m v m' v' hgm hgm'
      (by rw [countBids_toBidList P m v ⟨hgm.1, hgm.2.1⟩ ⟨hgm.2.2.1, hgm.2.2.2⟩]; exact hp) hdev_c
    rw [countBids_toBidList P m v ⟨hgm.1, hgm.2.1⟩ ⟨hgm.2.2.1, hgm.2.2.2⟩,
        countBids_toBidList P' m' v' ⟨hgm'.1, hgm'.2.1⟩ ⟨hgm'.2.2.1, hgm'.2.2.2⟩] at hres
    exact hres
  fnpSame := by
    intro P P'' m v m1 v1 hgm hg1 hp hdev
    have hdev_c : IsDev2 (countBids (toBidList P)) m v m1 v1 m1 v1 (countBids (toBidList P'')) := by
      intro x y
      by_cases hxy : 1 ≤ x ∧ x ≤ 3 ∧ 1 ≤ y ∧ y ≤ 4
      · rw [countBids_toBidList P x y ⟨hxy.1, hxy.2.1⟩ ⟨hxy.2.2.1, hxy.2.2.2⟩,
            countBids_toBidList P'' x y ⟨hxy.1, hxy.2.1⟩ ⟨hxy.2.2.1, hxy.2.2.2⟩]
        exact hdev x y
      · have hi1 : ind m v x y = 0 := by unfold ind; unfold grid at hgm; split <;> omega
        have hi2 : ind m1 v1 x y = 0 := by unfold ind; unfold grid at hg1; split <;> omega
        rw [countBids_toBidList_zero_offgrid P x y hxy, countBids_toBidList_zero_offgrid P'' x y hxy, hi1, hi2]
    have hres := hfnp.1 (toBidList P) (toBidList P'') m v m1 v1 hgm hg1
      (by rw [countBids_toBidList P m v ⟨hgm.1, hgm.2.1⟩ ⟨hgm.2.2.1, hgm.2.2.2⟩]; exact hp) hdev_c
    rw [countBids_toBidList P m v ⟨hgm.1, hgm.2.1⟩ ⟨hgm.2.2.1, hgm.2.2.2⟩,
        countBids_toBidList P'' m1 v1 ⟨hg1.1, hg1.2.1⟩ ⟨hg1.2.2.1, hg1.2.2.2⟩] at hres
    exact hres
  fnpDiff := by
    intro P P'' m v m1 v1 m2 v2 hgm hg1 hg2 hp hne hdev
    have hdev_c : IsDev2 (countBids (toBidList P)) m v m1 v1 m2 v2 (countBids (toBidList P'')) := by
      intro x y
      by_cases hxy : 1 ≤ x ∧ x ≤ 3 ∧ 1 ≤ y ∧ y ≤ 4
      · rw [countBids_toBidList P x y ⟨hxy.1, hxy.2.1⟩ ⟨hxy.2.2.1, hxy.2.2.2⟩,
            countBids_toBidList P'' x y ⟨hxy.1, hxy.2.1⟩ ⟨hxy.2.2.1, hxy.2.2.2⟩]
        exact hdev x y
      · have hi1 : ind m v x y = 0 := by unfold ind; unfold grid at hgm; split <;> omega
        have hi2 : ind m1 v1 x y = 0 := by unfold ind; unfold grid at hg1; split <;> omega
        have hi3 : ind m2 v2 x y = 0 := by unfold ind; unfold grid at hg2; split <;> omega
        rw [countBids_toBidList_zero_offgrid P x y hxy, countBids_toBidList_zero_offgrid P'' x y hxy, hi1, hi2, hi3]
    have hres := hfnp.2 (toBidList P) (toBidList P'') m v m1 v1 m2 v2 hgm hg1 hg2
      (by rw [countBids_toBidList P m v ⟨hgm.1, hgm.2.1⟩ ⟨hgm.2.2.1, hgm.2.2.2⟩]; exact hp) hne hdev_c
    rw [countBids_toBidList P m v ⟨hgm.1, hgm.2.1⟩ ⟨hgm.2.2.1, hgm.2.2.2⟩,
        countBids_toBidList P'' m1 v1 ⟨hg1.1, hg1.2.1⟩ ⟨hg1.2.2.1, hg1.2.2.2⟩,
        countBids_toBidList P'' m2 v2 ⟨hg2.1, hg2.2.1⟩ ⟨hg2.2.2.1, hg2.2.2.2⟩] at hres
    exact hres

theorem opt_full_toBidList (P : Prof) : opt_full (toBidList P) = opt P := by
  unfold opt_full opt topV
  rw [countBids_toBidList P 1 4 (by omega) (by omega), countBids_toBidList P 1 3 (by omega) (by omega),
      countBids_toBidList P 1 2 (by omega) (by omega), countBids_toBidList P 1 1 (by omega) (by omega),
      countBids_toBidList P 2 4 (by omega) (by omega), countBids_toBidList P 2 3 (by omega) (by omega),
      countBids_toBidList P 2 2 (by omega) (by omega), countBids_toBidList P 2 1 (by omega) (by omega),
      countBids_toBidList P 3 4 (by omega) (by omega), countBids_toBidList P 3 3 (by omega) (by omega),
      countBids_toBidList P 3 2 (by omega) (by omega), countBids_toBidList P 3 1 (by omega) (by omega)]

theorem farkas_ub_universal (M : FullMechanism)
    (_hsym : IsSym M) (hfeas : IsFeas M) (hnpt : IsNPT M) (hir : IsIR M) (hdsic : IsDSIC M) (hfnp : IsFNP M) :
    (∀ N : Nat, N ≥ 3 →
      ∃ bs : BidList, validBidList bs ∧ bs.length ≤ N ∧
        U_den N * W_full M bs ≤ U_num N * opt_full bs * M.D) ∧
    (U_num 3 = 159 ∧ U_den 3 = 168 ∧ U_num 4 = 271 ∧ U_den 4 = 292) ∧
    (∀ epsNum epsDen : Int, epsNum > 0 → epsDen > 0 →
      ∃ N : Nat, N ≥ 3 ∧
        ∃ bs : BidList, validBidList bs ∧ bs.length ≤ N ∧
          (31 * epsDen) * W_full M bs ≤ (28 * epsDen + 31 * epsNum) * opt_full bs * M.D) := by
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

-- ============================================================================
-- 7. ARBITRARY-ARITY `1 -> k` (`∀ k >= 1`) FALSE-NAME-PROOFNESS
--    (`IsFNP_allK`) VIA FULL 3-CHANNEL MULTILINEAR HYPERCUBE CONVEXITY (V = 4)
-- ============================================================================

def bundleOf : Nat → Bundle
  | 1 => Bundle.A
  | 2 => Bundle.B
  | _ => Bundle.AB

theorem chOf_bundleOf (m : Nat) (h1 : 1 ≤ m) (h3 : m ≤ 3) : chOf (bundleOf m) = m := by
  have hm : m = 1 ∨ m = 2 ∨ m = 3 := by omega
  rcases hm with rfl | rfl | rfl <;> rfl

def validFakes (f : BidList) : Prop :=
  f ≠ [] ∧ ∀ b ∈ f, 1 ≤ b.2 ∧ b.2 ≤ 4

def dPos (P' : Prof) (c w : Nat) : Int :=
  if P' c w = 0 then 1 else (P' c w : Int)

def chDenom (P' : Prof) (c : Nat) : Int :=
  dPos P' c 1 * dPos P' c 2 * dPos P' c 3 * dPos P' c 4

def chCof (P' : Prof) (c w : Nat) : Int :=
  match w with
  | 1 => dPos P' c 2 * dPos P' c 3 * dPos P' c 4
  | 2 => dPos P' c 1 * dPos P' c 3 * dPos P' c 4
  | 3 => dPos P' c 1 * dPos P' c 2 * dPos P' c 4
  | _ => dPos P' c 1 * dPos P' c 2 * dPos P' c 3

def allDenom (P' : Prof) : Int :=
  chDenom P' 1 * chDenom P' 2 * chDenom P' 3

theorem dPos_pos (P' : Prof) (c w : Nat) : 1 ≤ dPos P' c w := by
  unfold dPos; split <;> omega

theorem chCof_pos (P' : Prof) (c w : Nat) : 1 ≤ chCof P' c w := by
  have h1 := dPos_pos P' c 1
  have h2 := dPos_pos P' c 2
  have h3 := dPos_pos P' c 3
  have h4 := dPos_pos P' c 4
  have mul3 : ∀ a b d : Int, 1 ≤ a → 1 ≤ b → 1 ≤ d → 1 ≤ a * b * d := fun a b d ha hb hd => by
    have hab : 1 ≤ a * b := Int.mul_le_mul ha hb (by omega) (by omega)
    exact Int.mul_le_mul hab hd (by omega) (by omega)
  unfold chCof
  match w with
  | 1 => exact mul3 _ _ _ h2 h3 h4
  | 2 => exact mul3 _ _ _ h1 h3 h4
  | 3 => exact mul3 _ _ _ h1 h2 h4
  | 0 => exact mul3 _ _ _ h1 h2 h3
  | _ + 4 => exact mul3 _ _ _ h1 h2 h3

theorem chDenom_pos (P' : Prof) (c : Nat) : 1 ≤ chDenom P' c := by
  have h1 := dPos_pos P' c 1
  have h2 := dPos_pos P' c 2
  have h3 := dPos_pos P' c 3
  have h4 := dPos_pos P' c 4
  unfold chDenom
  have h12 : 1 ≤ dPos P' c 1 * dPos P' c 2 := Int.mul_le_mul h1 h2 (by omega) (by omega)
  have h123 : 1 ≤ dPos P' c 1 * dPos P' c 2 * dPos P' c 3 := Int.mul_le_mul h12 h3 (by omega) (by omega)
  exact Int.mul_le_mul h123 h4 (by omega) (by omega)

theorem dPos_mul_chCof (P' : Prof) (c w : Nat) (h1 : 1 ≤ w) (h4 : w ≤ 4) :
    dPos P' c w * chCof P' c w = chDenom P' c := by
  have hw : w = 1 ∨ w = 2 ∨ w = 3 ∨ w = 4 := by omega
  rcases hw with rfl | rfl | rfl | rfl <;> (simp only [chCof, chDenom]; ac_rfl)

theorem countBids_append (bs1 bs2 : BidList) (m v : Nat) :
    countBids (bs1 ++ bs2) m v = countBids bs1 m v + countBids bs2 m v := by
  unfold countBids; simp [List.filter_append, List.length_append]

theorem countBids_cons (b : Bundle × Nat) (bs : BidList) (m v : Nat) :
    countBids (b :: bs) m v = countBids bs m v + (if chOf b.1 = m ∧ b.2 = v then 1 else 0) := by
  unfold countBids; simp only [List.filter_cons]
  by_cases h : chOf b.1 = m ∧ b.2 = v <;> simp [h]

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

def IsFNP_allK (M : FullMechanism) : Prop :=
  ∀ (r f : BidList) (m v : Nat),
    grid m v →
    (∀ b ∈ r, 1 ≤ b.2 ∧ b.2 ≤ 4) →
    validFakes f →
    let bs := (bundleOf m, v) :: r
    (countBids bs m v : Int) * coalitionUtilScaled M r f m v ≤
      allDenom (countBids (r ++ f)) * U_full M bs m v

theorem topV_mono_add (R F : Prof) (c : Nat) :
    topV R c ≤ topV (fun x y => R x y + F x y) c := by
  unfold topV
  by_cases r4 : R c 4 > 0
  · simp [r4, show R c 4 + F c 4 > 0 by omega]
  · by_cases r3 : R c 3 > 0
    · by_cases p4 : R c 4 + F c 4 > 0 <;> simp [r4, r3, p4, show R c 3 + F c 3 > 0 by omega]
    · by_cases r2 : R c 2 > 0
      · by_cases p4 : R c 4 + F c 4 > 0 <;> by_cases p3 : R c 3 + F c 3 > 0 <;>
          simp [r4, r3, r2, p4, p3, show R c 2 + F c 2 > 0 by omega]
      · by_cases r1 : R c 1 > 0
        · by_cases p4 : R c 4 + F c 4 > 0 <;> by_cases p3 : R c 3 + F c 3 > 0 <;> by_cases p2 : R c 2 + F c 2 > 0 <;>
            simp [r4, r3, r2, r1, p4, p3, p2, show R c 1 + F c 1 > 0 by omega]
        · simp [r4, r3, r2, r1]

theorem topV_eq_when_rival_at_top (R F : Prof) (c : Nat)
    (hp : topV (fun x y => R x y + F x y) c > 0)
    (hr : R c (topV (fun x y => R x y + F x y) c) > 0) :
    topV R c = topV (fun x y => R x y + F x y) c := by
  have hle := topV_mono_add R F c
  have hge := topV_ge_of_pos R c (topV (fun x y => R x y + F x y) c) (by omega) (topV_le4 _ c) hr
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
  have ht := topV_le4 (fun x y => R x y + F x y) c
  have htc : topV (fun x y => R x y + F x y) c = 1 ∨
             topV (fun x y => R x y + F x y) c = 2 ∨
             topV (fun x y => R x y + F x y) c = 3 ∨
             topV (fun x y => R x y + F x y) c = 4 := by omega
  rcases htc with h1 | h2 | h3 | h4
  · rw [h1] at huniq hlt ⊢
    have hr0 : topV R c = 0 := by omega
    rw [hr0]; unfold topV at h1; unfold secondV
    by_cases p4 : R c 4 + F c 4 > 0
    · simp [p4] at h1
    · by_cases p3 : R c 3 + F c 3 > 0
      · simp [p4, p3] at h1
      · by_cases p2 : R c 2 + F c 2 > 0
        · simp [p4, p3, p2] at h1
        · simp [show ¬(R c 4 + F c 4 ≥ 2) by omega, show ¬(R c 4 + F c 4 = 1) by omega,
                show ¬(R c 3 + F c 3 ≥ 2) by omega, show ¬(R c 3 + F c 3 = 1) by omega,
                show ¬(R c 2 + F c 2 ≥ 2) by omega, show ¬(R c 2 + F c 2 = 1) by omega,
                show ¬(R c 1 + F c 1 ≥ 2) by omega]
  · rw [h2] at huniq hlt ⊢
    unfold topV at h2; unfold secondV
    by_cases p4 : R c 4 + F c 4 > 0
    · simp [p4] at h2
    · by_cases p3 : R c 3 + F c 3 > 0
      · simp [p4, p3] at h2
      · have hrc : topV R c = 0 ∨ topV R c = 1 := by omega
        rcases hrc with hr0 | hr1
        · rw [hr0]
          simp [show ¬(R c 4 + F c 4 ≥ 2) by omega, show ¬(R c 4 + F c 4 = 1) by omega,
                show ¬(R c 3 + F c 3 ≥ 2) by omega, show ¬(R c 3 + F c 3 = 1) by omega, huniq]
          split <;> omega
        · have hr1pos : R c 1 > 0 := by have := topV_pos_mem R c (by omega); rw [hr1] at this; exact this
          rw [hr1]
          simp [show ¬(R c 4 + F c 4 ≥ 2) by omega, show ¬(R c 4 + F c 4 = 1) by omega,
                show ¬(R c 3 + F c 3 ≥ 2) by omega, show ¬(R c 3 + F c 3 = 1) by omega,
                huniq, show R c 1 + F c 1 > 0 by omega]
  · rw [h3] at huniq hlt ⊢
    unfold topV at h3; unfold secondV
    by_cases p4 : R c 4 + F c 4 > 0
    · simp [p4] at h3
    · have hrc : topV R c = 0 ∨ topV R c = 1 ∨ topV R c = 2 := by omega
      rcases hrc with hr0 | hr1 | hr2
      · rw [hr0]
        simp [show ¬(R c 4 + F c 4 ≥ 2) by omega, show ¬(R c 4 + F c 4 = 1) by omega, huniq]
        split <;> (try split) <;> omega
      · have hr1pos : R c 1 > 0 := by have := topV_pos_mem R c (by omega); rw [hr1] at this; exact this
        rw [hr1]
        simp [show ¬(R c 4 + F c 4 ≥ 2) by omega, show ¬(R c 4 + F c 4 = 1) by omega,
              huniq, show R c 1 + F c 1 > 0 by omega]
        split <;> omega
      · have hr2pos : R c 2 > 0 := by have := topV_pos_mem R c (by omega); rw [hr2] at this; exact this
        rw [hr2]
        simp [show ¬(R c 4 + F c 4 ≥ 2) by omega, show ¬(R c 4 + F c 4 = 1) by omega,
              huniq, show R c 2 + F c 2 > 0 by omega]
  · rw [h4] at huniq hlt ⊢
    unfold secondV
    have hrc : topV R c = 0 ∨ topV R c = 1 ∨ topV R c = 2 ∨ topV R c = 3 := by omega
    rcases hrc with hr0 | hr1 | hr2 | hr3
    · rw [hr0]; simp [huniq]; split <;> (try split) <;> (try split) <;> omega
    · have hr1pos : R c 1 > 0 := by have := topV_pos_mem R c (by omega); rw [hr1] at this; exact this
      rw [hr1]; simp [huniq, show R c 1 + F c 1 > 0 by omega]; split <;> (try split) <;> omega
    · have hr2pos : R c 2 > 0 := by have := topV_pos_mem R c (by omega); rw [hr2] at this; exact this
      rw [hr2]; simp [huniq, show R c 2 + F c 2 > 0 by omega]; split <;> omega
    · have hr3pos : R c 3 > 0 := by have := topV_pos_mem R c (by omega); rw [hr3] at this; exact this
      rw [hr3]; simp [huniq, show R c 3 + F c 3 > 0 by omega]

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

def mechTopPayCh (P' : Prof) (c : Nat) : Int :=
  let t := topV P' c
  if t > 0 then mech28_31.Pay P' c t else 0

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
  have hrLe := topV_le4 R c
  have hpLe := topV_le4 P' c
  have hmono := topV_mono_add R F c
  have hpay_eq_1 : pTop > 0 → P' c pTop = 1 →
      optPayCh c (pTop, 1, 1, secondV P' c) (topV P' 1) (topV P' 2) (topV P' 3) = mechTopPayCh P' c := by
    intro hpos h1
    dsimp only [pTop] at hpos h1
    have hcc : c = 1 ∨ c = 2 ∨ c = 3 := by omega
    rcases hcc with rfl | rfl | rfl
    · unfold optPayCh mechTopPayCh mech28_31; dsimp only [pTop]; simp [hpos, h1]
    · unfold optPayCh mechTopPayCh mech28_31; dsimp only [pTop]; simp [hpos, h1]
    · unfold optPayCh mechTopPayCh mech28_31; dsimp only [pTop]; simp [hpos, h1]
  have hpay_eq_2 : pTop > 0 → P' c pTop ≠ 1 →
      optPayCh c (pTop, 1, 2, pTop) (topV P' 1) (topV P' 2) (topV P' 3) = mechTopPayCh P' c := by
    intro hpos hne
    dsimp only [pTop] at hpos hne
    have hcc : c = 1 ∨ c = 2 ∨ c = 3 := by omega
    rcases hcc with rfl | rfl | rfl
    · unfold optPayCh mechTopPayCh mech28_31; dsimp only [pTop]; simp [hpos, hne]
    · unfold optPayCh mechTopPayCh mech28_31; dsimp only [pTop]; simp [hpos, hne]
    · unfold optPayCh mechTopPayCh mech28_31; dsimp only [pTop]; simp [hpos, hne]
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

theorem sumV_top_only (t : Nat) (ht : t ≤ 4) (f : Nat → Int)
    (h0 : ∀ w, 1 ≤ w → w ≤ 4 → w ≠ t → f w = 0) :
    sumV f = if t = 0 then 0 else f t := by
  have hc : t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 ∨ t = 4 := by omega
  rcases hc with rfl | rfl | rfl | rfl | rfl
  · unfold sumV; rw [h0 1 (by omega) (by omega) (by omega), h0 2 (by omega) (by omega) (by omega),
                     h0 3 (by omega) (by omega) (by omega), h0 4 (by omega) (by omega) (by omega)]; simp
  · unfold sumV; rw [h0 2 (by omega) (by omega) (by omega), h0 3 (by omega) (by omega) (by omega),
                     h0 4 (by omega) (by omega) (by omega)]; simp
  · unfold sumV; rw [h0 1 (by omega) (by omega) (by omega), h0 3 (by omega) (by omega) (by omega),
                     h0 4 (by omega) (by omega) (by omega)]; simp
  · unfold sumV; rw [h0 1 (by omega) (by omega) (by omega), h0 2 (by omega) (by omega) (by omega),
                     h0 4 (by omega) (by omega) (by omega)]; simp
  · unfold sumV; rw [h0 1 (by omega) (by omega) (by omega), h0 2 (by omega) (by omega) (by omega),
                     h0 3 (by omega) (by omega) (by omega)]; simp

theorem d62_coalitionUtilScaled_eq (r f : BidList) (m v : Nat) (hgm : grid m v) :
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
    coalitionUtilScaled d62FullMech r f m v =
      K * (
        (if m = 1 then (v : Int) * (mA * dB * dG * (qa_i a b g + qab_i a b g) + dA * dB * mG * qg_i a b g)
         else if m = 2 then (v : Int) * (dA * mB * dG * (qb_i a b g + qab_i a b g) + dA * dB * mG * qg_i a b g)
         else (v : Int) * (mA * mB * dG * qab_i a b g + dA * dB * mG * qg_i a b g))
        - (mA * dB * dG * mechTopPayCh P' 1 + dA * mB * dG * mechTopPayCh P' 2 + dA * dB * mG * mechTopPayCh P' 3)) := by
  intro P' F a b g mA mB mG dA dB dG kA kB kG K
  have ha4 := topV_le4 P' 1; have hb4 := topV_le4 P' 2; have hg4 := topV_le4 P' 3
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
      simp only [h0, ↓reduceIte]; rw [← hd, Int.mul_comm, dPos_mul_chCof P' 1 a (by omega) ha4]
  have hD2 : chDenom P' 2 = kB * dB := by
    dsimp only [kB, dB]; by_cases h0 : b = 0
    · simp [h0]
    · have hp : P' 2 b > 0 := topV_pos_mem P' 2 (by omega)
      have hd : dPos P' 2 b = (P' 2 b : Int) := by unfold dPos; simp [show P' 2 b ≠ 0 by omega]
      simp only [h0, ↓reduceIte]; rw [← hd, Int.mul_comm, dPos_mul_chCof P' 2 b (by omega) hb4]
  have hD3 : chDenom P' 3 = kG * dG := by
    dsimp only [kG, dG]; by_cases h0 : g = 0
    · simp [h0]
    · have hp : P' 3 g > 0 := topV_pos_mem P' 3 (by omega)
      have hd : dPos P' 3 g = (P' 3 g : Int) := by unfold dPos; simp [show P' 3 g ≠ 0 by omega]
      simp only [h0, ↓reduceIte]; rw [← hd, Int.mul_comm, dPos_mul_chCof P' 3 g (by omega) hg4]
  have hallD : allDenom P' = K * (dA * dB * dG) := by
    unfold allDenom; rw [hD1, hD2, hD3]; dsimp only [K]; ac_rfl
  have hsumX1 : sumV (fun x => (F 1 x : Int) * chCof P' 1 x * d62FullMech.X (r ++ f) 1 x) =
      kA * mA * (qa_i a b g + qab_i a b g) := by
    rw [sumV_top_only a ha4 _ (fun w _ _ hne => by
      have hw : w ≠ topV (countBids (r ++ f)) 1 := hne
      unfold d62FullMech mech28_31; dsimp only; simp [hw])]
    by_cases h0 : a = 0
    · simp [h0, mA]
    · have hap : a > 0 := by omega
      simp only [h0, ↓reduceIte, kA, mA, d62FullMech, mech28_31]
      dsimp only [P', a, b, g] at hap ⊢
      simp only [hap, and_self, ↓reduceIte]; ac_rfl
  have hsumX2 : sumV (fun x => (F 2 x : Int) * chCof P' 2 x * d62FullMech.X (r ++ f) 2 x) =
      kB * mB * (qb_i a b g + qab_i a b g) := by
    rw [sumV_top_only b hb4 _ (fun w _ _ hne => by
      have hw : w ≠ topV (countBids (r ++ f)) 2 := hne
      unfold d62FullMech mech28_31; dsimp only; simp [hw])]
    by_cases h0 : b = 0
    · simp [h0, mB]
    · have hbp : b > 0 := by omega
      simp only [h0, ↓reduceIte, kB, mB, d62FullMech, mech28_31]
      dsimp only [P', a, b, g] at hbp ⊢
      simp only [show (2 : Nat) ≠ 1 by decide, false_and, hbp, and_self, ↓reduceIte]; ac_rfl
  have hsumX3 : sumV (fun x => (F 3 x : Int) * chCof P' 3 x * d62FullMech.X (r ++ f) 3 x) =
      kG * mG * qg_i a b g := by
    rw [sumV_top_only g hg4 _ (fun w _ _ hne => by
      have hw : w ≠ topV (countBids (r ++ f)) 3 := hne
      unfold d62FullMech mech28_31; dsimp only; simp [hw])]
    by_cases h0 : g = 0
    · simp [h0, mG]
    · have hgp : g > 0 := by omega
      simp only [h0, ↓reduceIte, kG, mG, d62FullMech, mech28_31]
      dsimp only [P', a, b, g] at hgp ⊢
      simp only [show (3 : Nat) ≠ 1 by decide, show (3 : Nat) ≠ 2 by decide, false_and, hgp, and_self, ↓reduceIte]; ac_rfl
  have hsumY : sumV (fun x => sumV (fun y =>
      (F 1 x : Int) * chCof P' 1 x * (F 2 y : Int) * chCof P' 2 y * d62FullMech.Y (r ++ f) x y)) =
      kA * kB * mA * mB * qab_i a b g := by
    rw [sumV_top_only a ha4 _ (fun x _ _ hne => by
      have hx : x ≠ topV (countBids (r ++ f)) 1 := hne
      apply sumV_zero <;> (unfold d62FullMech mech28_31; dsimp only; simp [hx]))]
    by_cases ha0 : a = 0
    · simp [ha0, mA]
    · simp only [ha0, ↓reduceIte]
      rw [sumV_top_only b hb4 _ (fun y _ _ hne => by
        have hy : y ≠ topV (countBids (r ++ f)) 2 := hne
        unfold d62FullMech mech28_31; dsimp only; simp [hy])]
      by_cases hb0 : b = 0
      · simp [hb0, mB]
      · have hap : a > 0 := by omega
        have hbp : b > 0 := by omega
        simp only [ha0, hb0, ↓reduceIte, kA, kB, mA, mB, d62FullMech, mech28_31]
        dsimp only [P', a, b, g] at hap hbp ⊢
        simp only [hap, hbp, and_self, ↓reduceIte]; ac_rfl
  have hsumP1 : sumV (fun x => (F 1 x : Int) * chCof P' 1 x * d62FullMech.Pay (r ++ f) 1 x) =
      kA * mA * mechTopPayCh P' 1 := by
    rw [sumV_top_only a ha4 _ (fun w _ _ hne => by
      have hw : w ≠ topV (countBids (r ++ f)) 1 := hne
      unfold d62FullMech mech28_31; dsimp only; simp [hw])]
    by_cases h0 : a = 0
    · simp [h0, mA]
    · have hap : a > 0 := by omega
      simp only [h0, ↓reduceIte, kA, mA, d62FullMech, mechTopPayCh]
      dsimp only [P', a] at hap ⊢
      simp only [hap, ↓reduceIte]; ac_rfl
  have hsumP2 : sumV (fun x => (F 2 x : Int) * chCof P' 2 x * d62FullMech.Pay (r ++ f) 2 x) =
      kB * mB * mechTopPayCh P' 2 := by
    rw [sumV_top_only b hb4 _ (fun w _ _ hne => by
      have hw : w ≠ topV (countBids (r ++ f)) 2 := hne
      unfold d62FullMech mech28_31; dsimp only; simp [hw])]
    by_cases h0 : b = 0
    · simp [h0, mB]
    · have hbp : b > 0 := by omega
      simp only [h0, ↓reduceIte, kB, mB, d62FullMech, mechTopPayCh]
      dsimp only [P', b] at hbp ⊢
      simp only [hbp, ↓reduceIte]; ac_rfl
  have hsumP3 : sumV (fun x => (F 3 x : Int) * chCof P' 3 x * d62FullMech.Pay (r ++ f) 3 x) =
      kG * mG * mechTopPayCh P' 3 := by
    rw [sumV_top_only g hg4 _ (fun w _ _ hne => by
      have hw : w ≠ topV (countBids (r ++ f)) 3 := hne
      unfold d62FullMech mech28_31; dsimp only; simp [hw])]
    by_cases h0 : g = 0
    · simp [h0, mG]
    · have hgp : g > 0 := by omega
      simp only [h0, ↓reduceIte, kG, mG, d62FullMech, mechTopPayCh]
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

theorem d62FullMech_isFNP_allK : IsFNP_allK d62FullMech := by
  intro r f m v hgm _hr _hf
  dsimp only
  let bs := (bundleOf m, v) :: r
  let R := countBids r
  let F := countBids f
  let P' := countBids (r ++ f)
  have hP'_add : P' = (fun x y => R x y + F x y) := by
    funext x y; exact countBids_append r f x y
  have hcoll := d62_coalitionUtilScaled_eq r f m v hgm
  dsimp only at hcoll
  rcases hcoll with ⟨hKpos, hallD, hcu_eq⟩
  rcases channel_corner_pair R F 1 (by omega) (by omega) with
    ⟨oA0, oA1, hA0m, hA1m, ha0, ha1, hmA0, hmAd, hdA1, halA, hpA⟩
  rcases channel_corner_pair R F 2 (by omega) (by omega) with
    ⟨oB0, oB1, hB0m, hB1m, hb0, hb1, hmB0, hmBd, hdB1, halB, hpB⟩
  rcases channel_corner_pair R F 3 (by omega) (by omega) with
    ⟨oG0, oG1, hG0m, hG1m, hg0, hg1, hmG0, hmGd, hdG1, halG, hpG⟩
  rw [← hP'_add] at ha0 ha1 hb0 hb1 hg0 hg1 hmA0 hmAd hdA1 halA hpA hmB0 hmBd hdB1 halB hpB hmG0 hmGd hdG1 halG hpG
  have haR := topV_le4 R 1; have hbR := topV_le4 R 2; have hgR := topV_le4 R 3
  let ut := uTrueOf (topV R 1) (topV R 2) (topV R 3) m v
  have c000 : evalCorner m v oA0 oB0 oG0 ≤ ut := corner_le_uTrue haR hbR hgR ⟨hgm.1, hgm.2.1⟩ ⟨hgm.2.2.1, hgm.2.2.2⟩ hA0m hB0m hG0m
  have c001 : evalCorner m v oA0 oB0 oG1 ≤ ut := corner_le_uTrue haR hbR hgR ⟨hgm.1, hgm.2.1⟩ ⟨hgm.2.2.1, hgm.2.2.2⟩ hA0m hB0m hG1m
  have c010 : evalCorner m v oA0 oB1 oG0 ≤ ut := corner_le_uTrue haR hbR hgR ⟨hgm.1, hgm.2.1⟩ ⟨hgm.2.2.1, hgm.2.2.2⟩ hA0m hB1m hG0m
  have c011 : evalCorner m v oA0 oB1 oG1 ≤ ut := corner_le_uTrue haR hbR hgR ⟨hgm.1, hgm.2.1⟩ ⟨hgm.2.2.1, hgm.2.2.2⟩ hA0m hB1m hG1m
  have c100 : evalCorner m v oA1 oB0 oG0 ≤ ut := corner_le_uTrue haR hbR hgR ⟨hgm.1, hgm.2.1⟩ ⟨hgm.2.2.1, hgm.2.2.2⟩ hA1m hB0m hG0m
  have c101 : evalCorner m v oA1 oB0 oG1 ≤ ut := corner_le_uTrue haR hbR hgR ⟨hgm.1, hgm.2.1⟩ ⟨hgm.2.2.1, hgm.2.2.2⟩ hA1m hB0m hG1m
  have c110 : evalCorner m v oA1 oB1 oG0 ≤ ut := corner_le_uTrue haR hbR hgR ⟨hgm.1, hgm.2.1⟩ ⟨hgm.2.2.1, hgm.2.2.2⟩ hA1m hB1m hG0m
  have c111 : evalCorner m v oA1 oB1 oG1 ≤ ut := corner_le_uTrue haR hbR hgR ⟨hgm.1, hgm.2.1⟩ ⟨hgm.2.2.1, hgm.2.2.2⟩ hA1m hB1m hG1m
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
  have hscaled : coalitionUtilScaled d62FullMech r f m v ≤ allDenom P' * ut := by
    have hmul := Int.mul_le_mul_of_nonneg_left a0 (Int.le_trans (by decide : (0 : Int) ≤ 1) hKpos)
    dsimp only [P', F] at hmul
    rw [← hcu_eq, ← Int.mul_assoc, ← hallD] at hmul
    exact hmul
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
  have hUeq : U_full d62FullMech bs m v = ut := hmu.1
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

theorem d62_mech_universal_sound_allK :
    IsSym d62FullMech ∧
    IsFeas d62FullMech ∧
    IsNPT d62FullMech ∧
    IsIR d62FullMech ∧
    IsDSIC d62FullMech ∧
    IsFNP d62FullMech ∧
    IsFNP_allK d62FullMech ∧
    (∀ bs : BidList, validBidList bs →
      31 * W_full d62FullMech bs ≥ 28 * opt_full bs * d62FullMech.D) :=
  ⟨d62_mech_universal_sound.1, d62_mech_universal_sound.2.1, d62_mech_universal_sound.2.2.1,
   d62_mech_universal_sound.2.2.2.1, d62_mech_universal_sound.2.2.2.2.1,
   d62_mech_universal_sound.2.2.2.2.2.1, d62FullMech_isFNP_allK,
   d62_mech_universal_sound.2.2.2.2.2.2⟩

theorem universal_m2_V4_fnp_pinch :
    (IsSym d62FullMech ∧ IsFeas d62FullMech ∧ IsNPT d62FullMech ∧ IsIR d62FullMech ∧
     IsDSIC d62FullMech ∧ IsFNP d62FullMech ∧ IsFNP_allK d62FullMech ∧
     ∀ bs : BidList, validBidList bs →
       31 * W_full d62FullMech bs ≥ 28 * opt_full bs * d62FullMech.D) ∧
    (∀ M : FullMechanism, IsSym M → IsFeas M → IsNPT M → IsIR M → IsDSIC M → IsFNP M →
      (∀ N : Nat, N ≥ 3 →
        ∃ bs : BidList, validBidList bs ∧ bs.length ≤ N ∧
          U_den N * W_full M bs ≤ U_num N * opt_full bs * M.D) ∧
      (U_num 3 = 159 ∧ U_den 3 = 168 ∧ U_num 4 = 271 ∧ U_den 4 = 292) ∧
      (∀ epsNum epsDen : Int, epsNum > 0 → epsDen > 0 →
        ∃ N : Nat, N ≥ 3 ∧
          ∃ bs : BidList, validBidList bs ∧ bs.length ≤ N ∧
            (31 * epsDen) * W_full M bs ≤ (28 * epsDen + 31 * epsNum) * opt_full bs * M.D)) :=
  ⟨d62_mech_universal_sound_allK, farkas_ub_universal⟩

end Pinch28_31

#check @Pinch28_31.d62FullMech_isFNP_allK
#check @Pinch28_31.d62_mech_universal_sound_allK
#check @Pinch28_31.farkas_ub_universal
#check @Pinch28_31.universal_m2_V4_fnp_pinch
#print axioms Pinch28_31.d62FullMech_isFNP_allK
#print axioms Pinch28_31.d62_mech_universal_sound_allK
#print axioms Pinch28_31.farkas_ub_universal
#print axioms Pinch28_31.universal_m2_V4_fnp_pinch

/-
  COMPANION CAUCHY-REAL UPPER BOUND FOR DRILL-005 (m = 2, V = {1, 2, 3, 4}, exact pinch 28/31):
  Removes the fixed profile-independent integer denominator `M.D > 0` assumption completely!
  Pure-Init Lean 4.34.0 (0 imports, 0 Mathlib, 0 sorry, 0 warnings, 0 native_decide, 0 ofReduceBool,
  standard kernel axioms [propext, Classical.choice, Quot.sound] ONLY).

  Proves `farkas_ub_V4_real_R`:
    For EVERY real-valued anonymous mechanism `M : RealRandMech` over arbitrary Cauchy reals
    `RealR := Nat → Nat` satisfying `RealAxioms M` (with limiting inequalities `leR` and ZERO
    common integer denominator `D`) and EVERY `N ≥ 3`, there exists a profile `P` with
    `2 ≤ size P ≤ N` such that
        `leR (fun k => U4_den_nat N * W_real M P k) (fun k => U4_num_nat N * opt_nat P * k)`,
    where `U4_num_nat N = 47 + 112 * 2 ^ (N - 3)` and `U4_den_nat N = 44 + 124 * 2 ^ (N - 3)`
    (`U_4(3) = 159/168 = 53/56`, `U_4(4) = 271/292`, `inf_N U_4(N) = 28/31`).
-/


namespace Pinch28_31_Real

abbrev Prof := Nat → Nat → Nat

def ind (m0 v0 : Nat) : Prof := fun m v => if m = m0 ∧ v = v0 then 1 else 0

def grid (m v : Nat) : Prop := 1 ≤ m ∧ m ≤ 3 ∧ 1 ≤ v ∧ v ≤ 4

def size (P : Prof) : Nat :=
  P 1 1 + P 1 2 + P 1 3 + P 1 4 +
  P 2 1 + P 2 2 + P 2 3 + P 2 4 +
  P 3 1 + P 3 2 + P 3 3 + P 3 4

def topV (P : Prof) (m : Nat) : Nat :=
  if P m 4 > 0 then 4 else if P m 3 > 0 then 3 else if P m 2 > 0 then 2 else if P m 1 > 0 then 1 else 0

def opt_nat (P : Prof) : Nat :=
  if topV P 1 + topV P 2 ≥ topV P 3 then topV P 1 + topV P 2 else topV P 3

def IsDev1 (P : Prof) (m v m' v' : Nat) (P' : Prof) : Prop :=
  ∀ x y, P' x y + ind m v x y = P x y + ind m' v' x y

def IsDev2 (P : Prof) (m v m1 v1 m2 v2 : Nat) (P'' : Prof) : Prop :=
  ∀ x y, P'' x y + ind m v x y = P x y + ind m1 v1 x y + ind m2 v2 x y

def pAB (a b k : Nat) : Prof := fun x y => ind 1 a x y + ind 2 b x y + k * ind 3 4 x y
def pS (v : Nat) : Prof := fun x y => ind 1 v x y + ind 3 4 x y
def pCh (j : Nat) : Prof := fun x y => (j + 2) * ind 3 4 x y

/-- Nonnegative real numbers represented as Cauchy sequences `x : Nat → Nat`
    (`x k / k ≤ value ≤ (x k + 1) / k`), imposing NO common denominator `D`. -/
abbrev RealR := Nat → Nat

def regularR (x : RealR) : Prop := ∀ i j : Nat, x i * j ≤ (x j + 1) * i

/-- Bounded-slack regularity `x i / i ≤ (x j + C) / j` (closed under weighted sums `W_real = ∑ v·X`,
    avoiding the unit-slack defect where `v = 4` at probability `1/2` gives `W(1)=0, W(2)=4`). -/
def regularR_C (C : Nat) (x : RealR) : Prop := ∀ i j : Nat, x i * j ≤ (x j + C) * i

def boundedRegR (x : RealR) : Prop := ∃ C : Nat, regularR_C C x

/-- Limiting inequality `x ≤ y` on `RealR`: for every `e : Nat`, eventually `e * x k ≤ e * y k + k`. -/
def leR (x y : RealR) : Prop := ∀ e : Nat, ∃ K : Nat, ∀ k ≥ K, e * x k ≤ e * y k + k

def sumVN (f : Nat → Nat) : Nat := f 1 + f 2 + f 3 + f 4

/-- Real-valued randomized mechanism over arbitrary `RealR := Nat → Nat` (NO common denominator `D`). -/
structure RealRandMech where
  X   : Prof → Nat → Nat → RealR
  Pay : Prof → Nat → Nat → RealR
  Y   : Prof → Nat → Nat → RealR

def W_real (M : RealRandMech) (P : Prof) : RealR := fun k =>
  sumVN (fun v => v * M.X P 1 v k) +
  sumVN (fun v => v * M.X P 2 v k) +
  sumVN (fun v => v * M.X P 3 v k)

def covvN (m' m v : Nat) : Nat := if m' = m ∨ m' = 3 then v else 0

/-- Real-valued axioms on `RealRandMech` (cross-added in `Nat`, ZERO common denominator `D`).
    Uses `boundedRegR (W_real M P)` so ANY mechanism with `regularR` coordinates `X` (including
    fractional probabilities on value-4 bids) satisfies `regW` automatically. -/
structure RealAxioms (M : RealRandMech) : Prop where
  regW    : ∀ P, boundedRegR (W_real M P)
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

theorem pow2_pos (m : Nat) : (2 ^ m : Int) > 0 := by
  induction m with
  | zero => decide
  | succ k ih =>
    have h : (2 ^ (k + 1) : Int) = 2 * (2 ^ k : Int) := by rw [Int.pow_succ, Int.mul_comm]
    omega

theorem not_leR_regular_eventually (w : RealR) (a b : Nat) (hw : boundedRegR w) (_ha : a ≥ 1)
    (hnot : ¬ leR (fun k => a * w k) (fun k => b * k)) :
    ∃ e K : Nat, e ≥ 1 ∧ ∀ k ≥ K, e * (a * w k) > e * (b * k) + k := by
  rcases hw with ⟨C, hwC⟩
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
  let K0 := 2 * e0 * a * C + 1
  rcases hinf K0 with ⟨k0, hk0, hgt0⟩
  have hk0_pos : k0 > 0 := by omega
  refine ⟨2 * e0, 2 * e0 * a * C + 1, by omega, fun k hk => ?_⟩
  have hreg := hwC k0 k
  have h1 : e0 * a * (w k0 * k) ≤ e0 * a * ((w k + C) * k0) := Nat.mul_le_mul_left (e0 * a) hreg
  have h2 : e0 * a * (w k0 * k) = (e0 * (a * w k0)) * k := by ac_rfl
  have h3 : (e0 * (b * k0) + k0) * k < (e0 * (a * w k0)) * k :=
    Nat.mul_lt_mul_of_pos_right hgt0 (by omega)
  have h4 : (e0 * (b * k0) + k0) * k = (e0 * (b * k) + k) * k0 := by
    rw [Nat.add_mul, Nat.add_mul]; congr 1 <;> ac_rfl
  have h5 : e0 * a * ((w k + C) * k0) = (e0 * (a * w k) + e0 * a * C) * k0 := by
    rw [Nat.add_mul, Nat.mul_add, Nat.add_mul]; congr 1 <;> ac_rfl
  rw [h2] at h1; rw [h4] at h3; rw [h5] at h1
  have h6 : (e0 * (b * k) + k) * k0 < (e0 * (a * w k) + e0 * a * C) * k0 := Nat.lt_of_lt_of_le h3 h1
  have h7 : e0 * (b * k) + k < e0 * (a * w k) + e0 * a * C := Nat.lt_of_mul_lt_mul_right h6
  have h8 : 2 * (e0 * (b * k) + k) < 2 * (e0 * (a * w k) + e0 * a * C) := by omega
  have h9 : 2 * e0 * (b * k) + k + k = 2 * (e0 * (b * k) + k) := by
    rw [Nat.mul_add, Nat.mul_assoc]; omega
  have h10 : 2 * e0 * (a * w k) + 2 * e0 * a * C = 2 * (e0 * (a * w k) + e0 * a * C) := by
    rw [Nat.mul_add]; congr 1 <;> ac_rfl
  omega

/-- Automatic closure: if every allocation coordinate `M.X P m v` is `regularR`, then
    `W_real M P` satisfies `boundedRegR (W_real M P)` with explicit constant `C = 30`. -/
theorem boundedRegR_W_of_coords (M : RealRandMech) (P : Prof)
    (hx : ∀ m v, 1 ≤ m → m ≤ 3 → 1 ≤ v → v ≤ 4 → regularR (M.X P m v)) :
    boundedRegR (W_real M P) := by
  refine ⟨30, fun i j => ?_⟩
  have term : ∀ m v, 1 ≤ m → m ≤ 3 → 1 ≤ v → v ≤ 4 →
      v * M.X P m v i * j ≤ (v * M.X P m v j + v) * i := by
    intro m v hm1 hm3 hv1 hv4
    have h := Nat.mul_le_mul_left v (hx m v hm1 hm3 hv1 hv4 i j)
    have hL : v * (M.X P m v i * j) = v * M.X P m v i * j := by ac_rfl
    have hR : v * ((M.X P m v j + 1) * i) = (v * M.X P m v j + v) * i := by
      rw [Nat.add_mul, Nat.one_mul, Nat.mul_add, Nat.add_mul]; congr 1 <;> ac_rfl
    rw [hL, hR] at h; exact h
  have t11 := term 1 1 (by omega) (by omega) (by omega) (by omega)
  have t12 := term 1 2 (by omega) (by omega) (by omega) (by omega)
  have t13 := term 1 3 (by omega) (by omega) (by omega) (by omega)
  have t14 := term 1 4 (by omega) (by omega) (by omega) (by omega)
  have t21 := term 2 1 (by omega) (by omega) (by omega) (by omega)
  have t22 := term 2 2 (by omega) (by omega) (by omega) (by omega)
  have t23 := term 2 3 (by omega) (by omega) (by omega) (by omega)
  have t24 := term 2 4 (by omega) (by omega) (by omega) (by omega)
  have t31 := term 3 1 (by omega) (by omega) (by omega) (by omega)
  have t32 := term 3 2 (by omega) (by omega) (by omega) (by omega)
  have t33 := term 3 3 (by omega) (by omega) (by omega) (by omega)
  have t34 := term 3 4 (by omega) (by omega) (by omega) (by omega)
  unfold W_real sumVN
  simp only [Nat.add_mul] at t11 t12 t13 t14 t21 t22 t23 t24 t31 t32 t33 t34 ⊢
  omega

/-- Canonical rational embedding `p / D` into `RealR := Nat → Nat` via floor-scaling. -/
def embedQ (p D : Nat) : RealR := fun k => (p * k) / D

theorem regularR_embedQ (p D : Nat) (hD : D ≥ 1) : regularR (embedQ p D) := by
  intro i j
  unfold embedQ
  have h1 : (p * i / D) * D ≤ p * i := Nat.div_mul_le_self (p * i) D
  have h2 : p * j < (p * j / D + 1) * D := by
    have hm := Nat.div_add_mod (p * j) D
    have hr := Nat.mod_lt (p * j) (by omega : 0 < D)
    rw [Nat.add_mul, Nat.one_mul]
    rw [Nat.mul_comm D] at hm
    omega
  have h3 : (p * i / D) * j * D ≤ p * i * j := by
    have := Nat.mul_le_mul_right j h1
    have eL : (p * i / D) * D * j = (p * i / D) * j * D := by ac_rfl
    rw [eL] at this; exact this
  have h4 : p * i * j ≤ (p * j / D + 1) * i * D := by
    have := Nat.mul_le_mul_right i (Nat.le_of_lt h2)
    have eL : p * j * i = p * i * j := by ac_rfl
    have eR : (p * j / D + 1) * D * i = (p * j / D + 1) * i * D := by ac_rfl
    rw [eL, eR] at this; exact this
  exact Nat.le_of_mul_le_mul_right (Nat.le_trans h3 h4) (by omega : 0 < D)

/-- Exact Init-only rational order-embedding reflection theorem:
    `leR (c * embedQ p D) (b * id) ↔ c * p ≤ b * D`. -/
theorem leR_embedQ_iff (c p b D : Nat) (hD : D ≥ 1) :
    leR (fun k => c * embedQ p D k) (fun k => b * k) ↔ c * p ≤ b * D := by
  constructor
  · intro hle
    apply Classical.byContradiction
    intro hgt
    have hstrict : b * D + 1 ≤ c * p := by omega
    rcases hle ((c + 1) * D) with ⟨K, hK⟩
    let k := max K ((c + 1) * D + 1)
    have hkK : k ≥ K := Nat.le_max_left ..
    have hkC : k ≥ (c + 1) * D + 1 := Nat.le_max_right ..
    have hstep := hK k hkK
    dsimp only [embedQ] at hstep
    have hdiv : p * k < (p * k / D + 1) * D := by
      have hm := Nat.div_add_mod (p * k) D
      have hr := Nat.mod_lt (p * k) (by omega : 0 < D)
      rw [Nat.add_mul, Nat.one_mul]
      rw [Nat.mul_comm D] at hm
      omega
    have hmul : c * (p * k) ≤ c * ((p * k / D + 1) * D) := Nat.mul_le_mul_left c (Nat.le_of_lt hdiv)
    have hbig : (c + 1) * (c * (p * k / D) * D) ≤ (c + 1) * D * (b * k) + k := by
      have eL : (c + 1) * (c * (p * k / D) * D) = (c + 1) * D * (c * (p * k / D)) := by ac_rfl
      rw [eL]; exact hstep
    have hcp : (b * D + 1) * k ≤ c * p * k := Nat.mul_le_mul_right k hstrict
    have hcp' : c * (p * k) = c * p * k := by ac_rfl
    have hmul' : c * ((p * k / D + 1) * D) = c * (p * k / D) * D + c * D := by
      rw [Nat.add_mul, Nat.one_mul, Nat.mul_add]; congr 1 <;> ac_rfl
    rw [hcp', hmul'] at hmul
    have hlow : (c + 1) * ((b * D + 1) * k) ≤ (c + 1) * (c * (p * k / D) * D + c * D) :=
      Nat.mul_le_mul_left (c + 1) (Nat.le_trans hcp hmul)
    have e1 : (c + 1) * ((b * D + 1) * k) = (c + 1) * D * (b * k) + (c + 1) * k := by
      rw [Nat.add_mul (b * D) 1 k, Nat.one_mul, Nat.mul_add]; congr 1; ac_rfl
    have e2 : (c + 1) * (c * (p * k / D) * D + c * D) = (c + 1) * (c * (p * k / D) * D) + (c + 1) * (c * D) := by
      rw [Nat.mul_add]
    rw [e1, e2] at hlow
    have hck : (c + 1) * (c * D) + k < (c + 1) * k := by
      have hc1 : c ≥ 1 := by
        by_cases hc0 : c = 0
        · subst hc0; simp at hgt
        · omega
      have h2 : (c + 1) * (c * D) = c * ((c + 1) * D) := by ac_rfl
      have h3 : (c + 1) * (c * D) < c * k := by
        have hk2 : (c + 1) * D < k := by omega
        rw [h2]; exact Nat.mul_lt_mul_of_pos_left hk2 (by omega)
      have eR : (c + 1) * k = c * k + k := by rw [Nat.add_mul, Nat.one_mul]
      omega
    omega
  · intro hle e
    refine ⟨0, fun k _ => ?_⟩
    dsimp only [embedQ]
    have h1 : (p * k / D) * D ≤ p * k := Nat.div_mul_le_self (p * k) D
    have h2 : c * (p * k / D) * D ≤ c * p * k := by
      have hm := Nat.mul_le_mul_left c h1
      have eL : c * ((p * k / D) * D) = c * (p * k / D) * D := by ac_rfl
      have eR : c * (p * k) = c * p * k := by ac_rfl
      rw [eL, eR] at hm; exact hm
    have h3 : c * p * k ≤ b * D * k := Nat.mul_le_mul_right k hle
    have h4 : c * (p * k / D) * D ≤ b * k * D := by
      have eR : b * D * k = b * k * D := by ac_rfl
      rw [← eR]; exact Nat.le_trans h2 h3
    have h5 : c * (p * k / D) ≤ b * k := Nat.le_of_mul_le_mul_right h4 (by omega : 0 < D)
    have h6 := Nat.mul_le_mul_left e h5
    omega

/-- Non-vacuity witness: a value-4 bid allocated with probability 1/2 (`embedQ 1 2`) satisfies
    `boundedRegR` (`C = 4`) even though it violates unit-slack `regularR` (`W(1)=0, W(2)=4`). -/
theorem half_v4_witness_boundedRegR :
    boundedRegR (fun k => 4 * embedQ 1 2 k) ∧ ¬ regularR (fun k => 4 * embedQ 1 2 k) := by
  constructor
  · refine ⟨4, fun i j => ?_⟩
    have h := Nat.mul_le_mul_left 4 (regularR_embedQ 1 2 (by omega) i j)
    have eL : 4 * (embedQ 1 2 i * j) = 4 * embedQ 1 2 i * j := by ac_rfl
    have eR : 4 * ((embedQ 1 2 j + 1) * i) = (4 * embedQ 1 2 j + 4) * i := by
      rw [Nat.add_mul, Nat.one_mul, Nat.mul_add, Nat.add_mul]; congr 1 <;> ac_rfl
    rw [eL, eR] at h; exact h
  · intro hreg
    have h := hreg 2 1
    simp [embedQ] at h

/-- Non-vacuity of `RealAxioms`: explicitly inhabited by a concrete `RealRandMech` (zero mechanism). -/
theorem realAxioms_nonvacuous : ∃ M : RealRandMech, RealAxioms M := by
  refine ⟨⟨fun _ _ _ _ => 0, fun _ _ _ _ => 0, fun _ _ _ _ => 0⟩, ?_⟩
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro P; exact ⟨0, fun _ _ => by simp [W_real, sumVN]⟩
  · intro _ _ _ _ _; exact ⟨rfl, rfl⟩
  · intro _ _ _ _ _; rfl
  · intro _ e; refine ⟨0, fun k _ => by simp [sumVN]⟩
  · intro _ _ e; refine ⟨0, fun k _ => by simp [sumVN]⟩
  · intro _ _ e; refine ⟨0, fun k _ => by simp [sumVN]⟩
  · intro _ _ _ e; refine ⟨0, fun k _ => by simp⟩
  · intro _ _ _ _ _ _ _ _ _ _ e; refine ⟨0, fun k _ => by simp⟩
  · intro _ _ _ _ _ _ _ _ _ _ e; refine ⟨0, fun k _ => by simp⟩
  · intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ e; refine ⟨0, fun k _ => by simp⟩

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

/-- Slack-tolerant V=4 Farkas contradiction core (top slack 62*δ, bot slack 248*δ + 12*δ = 260*δ). -/
theorem farkas_core_V4_slack
    (N : Nat) (D δ μ : Int) (_hδ : δ ≥ 0)
    (qA1 qB1 qAB1 qG1 pA1 : Int) (hqA1 : qA1 + δ ≥ 0) (hsimA1 : qA1 + qB1 + qAB1 + qG1 ≤ D + δ)
    (heffA1 : (44 + 124 * (2 ^ (N - 3) : Int)) * (1 * qA1 + 4 * qB1 + 5 * qAB1 + 4 * qG1)
              ≥ (47 + 112 * (2 ^ (N - 3) : Int)) * 5 * D + μ)
    (hirA1 : pA1 ≤ 1 * (qA1 + qAB1) + δ)
    (qA2 qB2 qAB2 qG2 pA2 : Int) (hqA2 : qA2 + δ ≥ 0) (hsimA2 : qA2 + qB2 + qAB2 + qG2 ≤ D + δ)
    (heffA2 : (44 + 124 * (2 ^ (N - 3) : Int)) * (2 * qA2 + 4 * qB2 + 6 * qAB2 + 4 * qG2)
              ≥ (47 + 112 * (2 ^ (N - 3) : Int)) * 6 * D + μ)
    (qA3 qB3 qAB3 qG3 pA3 : Int) (hqA3 : qA3 + δ ≥ 0) (hsimA3 : qA3 + qB3 + qAB3 + qG3 ≤ D + δ)
    (heffA3 : (44 + 124 * (2 ^ (N - 3) : Int)) * (3 * qA3 + 4 * qB3 + 7 * qAB3 + 4 * qG3)
              ≥ (47 + 112 * (2 ^ (N - 3) : Int)) * 7 * D + μ)
    (rA1 rB1 rAB1 rG1 pB1 : Int) (hrB1 : rB1 + δ ≥ 0) (hsimB1 : rA1 + rB1 + rAB1 + rG1 ≤ D + δ)
    (heffB1 : (44 + 124 * (2 ^ (N - 3) : Int)) * (4 * rA1 + 1 * rB1 + 5 * rAB1 + 4 * rG1)
              ≥ (47 + 112 * (2 ^ (N - 3) : Int)) * 5 * D + μ)
    (hirB1 : pB1 ≤ 1 * (rB1 + rAB1) + δ)
    (rA2 rB2 rAB2 rG2 pB2 : Int) (hrB2 : rB2 + δ ≥ 0) (hsimB2 : rA2 + rB2 + rAB2 + rG2 ≤ D + δ)
    (heffB2 : (44 + 124 * (2 ^ (N - 3) : Int)) * (4 * rA2 + 2 * rB2 + 6 * rAB2 + 4 * rG2)
              ≥ (47 + 112 * (2 ^ (N - 3) : Int)) * 6 * D + μ)
    (rA3 rB3 rAB3 rG3 pB3 : Int) (hrB3 : rB3 + δ ≥ 0) (hsimB3 : rA3 + rB3 + rAB3 + rG3 ≤ D + δ)
    (heffB3 : (44 + 124 * (2 ^ (N - 3) : Int)) * (4 * rA3 + 3 * rB3 + 7 * rAB3 + 4 * rG3)
              ≥ (47 + 112 * (2 ^ (N - 3) : Int)) * 7 * D + μ)
    (qA4 qB4 qAB4 qG4 pA4 pB4 : Int) (hqG4 : qG4 ≥ 0) (hsim4 : qA4 + qB4 + qAB4 + qG4 ≤ D + δ)
    (s1 g1 ps1 s2 g2 ps2 s3 g3 ps3 : Int)
    (hps1 : ps1 ≥ 0)
    (hsimS1 : s1 + g1 ≤ D + δ)
    (heffS1 : (44 + 124 * (2 ^ (N - 3) : Int)) * (1 * s1 + 4 * g1) ≥ (47 + 112 * (2 ^ (N - 3) : Int)) * 4 * D + μ)
    (hsimS2 : s2 + g2 ≤ D + δ)
    (heffS2 : (44 + 124 * (2 ^ (N - 3) : Int)) * (2 * s2 + 4 * g2) ≥ (47 + 112 * (2 ^ (N - 3) : Int)) * 4 * D + μ)
    (hsimS3 : s3 + g3 ≤ D + δ)
    (heffS3 : (44 + 124 * (2 ^ (N - 3) : Int)) * (3 * s3 + 4 * g3) ≥ (47 + 112 * (2 ^ (N - 3) : Int)) * 4 * D + μ)
    (qG_ch2 PG2 : Int)
    (hsim_ch2 : qG_ch2 ≤ D + δ)
    (hch_bound : 4 * qG_ch2 - PG2 + 4 * (2 ^ (N - 3) : Int) * δ ≥ 2 * (2 ^ (N - 3) : Int) * (4 * qAB4 - pA4 - pB4))
    (hdsic_A21 : 2 * (qA2 + qAB2) - pA2 + δ ≥ 2 * (qA1 + qAB1) - pA1)
    (hdsic_A32 : 3 * (qA3 + qAB3) - pA3 + δ ≥ 3 * (qA2 + qAB2) - pA2)
    (hdsic_A43 : 4 * (qA4 + qAB4) - pA4 + δ ≥ 4 * (qA3 + qAB3) - pA3)
    (hdsic_B21 : 2 * (rB2 + rAB2) - pB2 + δ ≥ 2 * (rB1 + rAB1) - pB1)
    (hdsic_B32 : 3 * (rB3 + rAB3) - pB3 + δ ≥ 3 * (rB2 + rAB2) - pB2)
    (hdsic_B43 : 4 * (qB4 + qAB4) - pB4 + δ ≥ 4 * (rB3 + rAB3) - pB3)
    (hdsic_S12 : 1 * s1 - ps1 + δ ≥ 1 * s2 - ps2)
    (hdsic_S23 : 2 * s2 - ps2 + δ ≥ 2 * s3 - ps3)
    (hdsic_S3c : 2 * (3 * s3 - ps3) + δ ≥ 3 * qG_ch2 - PG2)
    (hdom : (44 + 124 * (2 ^ (N - 3) : Int)) * ((62 + 260 * (2 ^ (N - 3) : Int)) * δ) <
            (11 + 22 * (2 ^ (N - 3) : Int)) * μ) :
    False := by
  let t : Int := (2 ^ (N - 3) : Int)
  have ht_pos : t > 0 := pow2_pos (N - 3)
  let rDen : Int := 44 + 124 * t
  let rNum : Int := 47 + 112 * t
  have hrDen_pos : rDen > 0 := by omega
  let W_top : Int := 2 * (1 * s1 + 4 * g1) + 3 * (2 * s2 + 4 * g2) + 6 * (3 * s3 + 4 * g3)
  have htop_lin : W_top + 3 * (4 * qG_ch2 - PG2) ≤ 47 * D + 62 * δ := by dsimp only [W_top]; omega
  let W_bot : Int :=
    6 * (1 * qA1 + 4 * qB1 + 5 * qAB1 + 4 * qG1) +
    3 * (2 * qA2 + 4 * qB2 + 6 * qAB2 + 4 * qG2) +
    2 * (3 * qA3 + 4 * qB3 + 7 * qAB3 + 4 * qG3) +
    6 * (4 * rA1 + 1 * rB1 + 5 * rAB1 + 4 * rG1) +
    3 * (4 * rA2 + 2 * rB2 + 6 * rAB2 + 4 * rG2) +
    2 * (4 * rA3 + 3 * rB3 + 7 * rAB3 + 4 * rG3)
  have hbot_lin : W_bot ≤ 112 * D + 6 * (4 * qAB4 - pA4 - pB4) + 248 * δ := by dsimp only [W_bot]; omega
  have hbot_scaled : t * W_bot ≤ t * (112 * D + 6 * (4 * qAB4 - pA4 - pB4) + 248 * δ) :=
    Int.mul_le_mul_of_nonneg_left hbot_lin (Int.le_of_lt ht_pos)
  have hch_bound' : 4 * qG_ch2 - PG2 + 4 * t * δ ≥ 2 * t * (4 * qAB4 - pA4 - pB4) := hch_bound
  have hcancel : t * (112 * D + 6 * (4 * qAB4 - pA4 - pB4) + 248 * δ) ≤
      112 * t * D + 3 * (4 * qG_ch2 - PG2) + 260 * t * δ := by
    have hmul : t * (112 * D + 6 * (4 * qAB4 - pA4 - pB4) + 248 * δ) =
                112 * t * D + 3 * (2 * t * (4 * qAB4 - pA4 - pB4)) + 248 * t * δ := by
      rw [Int.mul_add, Int.mul_add]
      have h6 : (6 : Int) = 3 * 2 := rfl
      congr 1; congr 1
      · ac_rfl
      · rw [h6]; ac_rfl
      · ac_rfl
    have h12 : 3 * (4 * t * δ) = 12 * (t * δ) := by
      have : (12 : Int) = 3 * 4 := rfl; rw [this]; ac_rfl
    have h248 : 248 * t * δ = 248 * (t * δ) := by ac_rfl
    have h260 : 260 * t * δ = 260 * (t * δ) := by ac_rfl
    omega
  have hW_upper : W_top + t * W_bot ≤ rNum * D + (62 + 260 * t) * δ := by
    have h1 := Int.le_trans hbot_scaled hcancel
    have hfac1 : 47 * D + 112 * t * D = rNum * D := by dsimp only [rNum]; rw [Int.add_mul]
    have hfac2 : 62 * δ + 260 * t * δ = (62 + 260 * t) * δ := by rw [Int.add_mul]
    omega
  have hW_upper_scaled : rDen * (W_top + t * W_bot) ≤ rDen * (rNum * D) + rDen * ((62 + 260 * t) * δ) := by
    have h := Int.mul_le_mul_of_nonneg_left hW_upper (Int.le_of_lt hrDen_pos)
    rw [Int.mul_add rDen (rNum * D)] at h; exact h
  have mul_swap : ∀ (c x : Int), rDen * (c * x) = c * (rDen * x) := fun c x => by ac_rfl
  have mul_rhs : ∀ (c w : Int), rNum * (c * w) * D = c * (rNum * w * D) := fun c w => by ac_rfl
  have heffS1' : rDen * (1 * s1 + 4 * g1) ≥ rNum * 4 * D + μ := heffS1
  have heffS2' : rDen * (2 * s2 + 4 * g2) ≥ rNum * 4 * D + μ := heffS2
  have heffS3' : rDen * (3 * s3 + 4 * g3) ≥ rNum * 4 * D + μ := heffS3
  have heffA1' : rDen * (1 * qA1 + 4 * qB1 + 5 * qAB1 + 4 * qG1) ≥ rNum * 5 * D + μ := heffA1
  have heffA2' : rDen * (2 * qA2 + 4 * qB2 + 6 * qAB2 + 4 * qG2) ≥ rNum * 6 * D + μ := heffA2
  have heffA3' : rDen * (3 * qA3 + 4 * qB3 + 7 * qAB3 + 4 * qG3) ≥ rNum * 7 * D + μ := heffA3
  have heffB1' : rDen * (4 * rA1 + 1 * rB1 + 5 * rAB1 + 4 * rG1) ≥ rNum * 5 * D + μ := heffB1
  have heffB2' : rDen * (4 * rA2 + 2 * rB2 + 6 * rAB2 + 4 * rG2) ≥ rNum * 6 * D + μ := heffB2
  have heffB3' : rDen * (4 * rA3 + 3 * rB3 + 7 * rAB3 + 4 * rG3) ≥ rNum * 7 * D + μ := heffB3
  have heff_top : rDen * W_top ≥ rNum * 44 * D + 11 * μ := by
    have h1 : rDen * W_top =
        2 * (rDen * (1 * s1 + 4 * g1)) + 3 * (rDen * (2 * s2 + 4 * g2)) + 6 * (rDen * (3 * s3 + 4 * g3)) := by
      dsimp only [W_top]; rw [Int.mul_add, Int.mul_add, mul_swap 2, mul_swap 3, mul_swap 6]
    have h2 : rNum * 44 * D = 2 * (rNum * 4 * D) + 3 * (rNum * 4 * D) + 6 * (rNum * 4 * D) := by
      have h44 : (44 : Int) = 2 * 4 + 3 * 4 + 6 * 4 := rfl
      rw [h44, Int.mul_add, Int.mul_add, Int.add_mul, Int.add_mul, mul_rhs 2 4, mul_rhs 3 4, mul_rhs 6 4]
    rw [h1, h2]; omega
  have heff_bot : rDen * W_bot ≥ rNum * 124 * D + 22 * μ := by
    have h1 : rDen * W_bot =
        6 * (rDen * (1 * qA1 + 4 * qB1 + 5 * qAB1 + 4 * qG1)) +
        3 * (rDen * (2 * qA2 + 4 * qB2 + 6 * qAB2 + 4 * qG2)) +
        2 * (rDen * (3 * qA3 + 4 * qB3 + 7 * qAB3 + 4 * qG3)) +
        6 * (rDen * (4 * rA1 + 1 * rB1 + 5 * rAB1 + 4 * rG1)) +
        3 * (rDen * (4 * rA2 + 2 * rB2 + 6 * rAB2 + 4 * rG2)) +
        2 * (rDen * (4 * rA3 + 3 * rB3 + 7 * rAB3 + 4 * rG3)) := by
      dsimp only [W_bot]
      rw [Int.mul_add, Int.mul_add, Int.mul_add, Int.mul_add, Int.mul_add,
          mul_swap 6, mul_swap 3, mul_swap 2, mul_swap 6, mul_swap 3, mul_swap 2]
    have h2 : rNum * 124 * D =
        6 * (rNum * 5 * D) + 3 * (rNum * 6 * D) + 2 * (rNum * 7 * D) +
        6 * (rNum * 5 * D) + 3 * (rNum * 6 * D) + 2 * (rNum * 7 * D) := by
      have h124 : (124 : Int) = 6 * 5 + 3 * 6 + 2 * 7 + 6 * 5 + 3 * 6 + 2 * 7 := rfl
      rw [h124, Int.mul_add, Int.mul_add, Int.mul_add, Int.mul_add, Int.mul_add,
          Int.add_mul, Int.add_mul, Int.add_mul, Int.add_mul, Int.add_mul,
          mul_rhs 6 5, mul_rhs 3 6, mul_rhs 2 7]
    rw [h1, h2]; omega
  have heff_bot_t : t * (rDen * W_bot) ≥ t * (rNum * 124 * D + 22 * μ) :=
    Int.mul_le_mul_of_nonneg_left heff_bot (Int.le_of_lt ht_pos)
  have hLHS_eq : rDen * (W_top + t * W_bot) = rDen * W_top + t * (rDen * W_bot) := by
    rw [Int.mul_add]; congr 1; ac_rfl
  have hRHS_eq : rNum * 44 * D + t * (rNum * 124 * D) = rDen * (rNum * D) := by
    have h1 : t * (rNum * 124 * D) = rNum * (124 * t) * D := by ac_rfl
    have h2 : rNum * 44 * D + rNum * (124 * t) * D = rNum * rDen * D := by
      dsimp only [rDen]; rw [← Int.add_mul, ← Int.mul_add]
    rw [h1, h2]; ac_rfl
  have hmu_eq : 11 * μ + t * (22 * μ) = (11 + 22 * t) * μ := by
    rw [Int.add_mul]; congr 1; ac_rfl
  rw [Int.mul_add t (rNum * 124 * D) (22 * μ)] at heff_bot_t
  have hdom' : rDen * ((62 + 260 * t) * δ) < (11 + 22 * t) * μ := hdom
  omega

theorem sumVN_eq_of_zero {f : Nat → Nat} (v : Nat)
    (h1 : v ≠ 1 → f 1 = 0) (h2 : v ≠ 2 → f 2 = 0) (h3 : v ≠ 3 → f 3 = 0) (h4 : v ≠ 4 → f 4 = 0)
    (hv : 1 ≤ v ∧ v ≤ 4) : sumVN f = f v := by
  unfold sumVN
  have hc : v = 1 ∨ v = 2 ∨ v = 3 ∨ v = 4 := by omega
  rcases hc with rfl | rfl | rfl | rfl
  · rw [h2 (by omega), h3 (by omega), h4 (by omega)]; omega
  · rw [h1 (by omega), h3 (by omega), h4 (by omega)]; omega
  · rw [h1 (by omega), h2 (by omega), h4 (by omega)]; omega
  · rw [h1 (by omega), h2 (by omega), h3 (by omega)]; omega

theorem sumVN_zero {f : Nat → Nat} (h1 : f 1 = 0) (h2 : f 2 = 0) (h3 : f 3 = 0) (h4 : f 4 = 0) :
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

def U4_num_nat (N : Nat) : Nat := 47 + 112 * 2 ^ (N - 3)
def U4_den_nat (N : Nat) : Nat := 44 + 124 * 2 ^ (N - 3)

/--
  MAIN COMPANION THEOREM — `farkas_ub_V4_real_R`:
  Removes the common integer denominator `M.D > 0` assumption on the V = {1,2,3,4} Farkas upper
  bound completely. For EVERY real-valued anonymous mechanism `M : RealRandMech` over arbitrary
  Cauchy reals `RealR := Nat → Nat` obeying `RealAxioms M` and EVERY `N ≥ 3`, there exists a
  profile `P` with `2 ≤ size P ≤ N` satisfying `eff(M, P) ≤ U_4(N) = (47 + 112·2^(N-3)) / (44 + 124·2^(N-3))`.
-/
theorem farkas_ub_V4_real_R (M : RealRandMech) (hM : RealAxioms M) (N : Nat) (hN : N ≥ 3) :
    ∃ P : Prof, 2 ≤ size P ∧ size P ≤ N ∧
      leR (fun k => U4_den_nat N * W_real M P k) (fun k => U4_num_nat N * opt_nat P * k) := by
  let kk := N - 2
  have hkk : kk ≥ 1 := by omega
  refine Classical.byContradiction (fun hne => ?_)
  have hall : ∀ P, 2 ≤ size P → size P ≤ N →
      ¬ leR (fun k => U4_den_nat N * W_real M P k) (fun k => U4_num_nat N * opt_nat P * k) :=
    fun P h1 h2 hP => hne ⟨P, h1, h2, hP⟩
  have hUden_pos : U4_den_nat N ≥ 1 := by unfold U4_den_nat; omega
  have hev : ∀ P, 2 ≤ size P → size P ≤ N →
      ∃ e K : Nat, e ≥ 1 ∧ ∀ k ≥ K, e * (U4_den_nat N * W_real M P k) > e * (U4_num_nat N * opt_nat P * k) + k := by
    intro P h1 h2
    exact not_leR_regular_eventually (W_real M P) (U4_den_nat N) (U4_num_nat N * opt_nat P)
      (hM.regW P) hUden_pos (hall P h1 h2)
  have pAB_sz : ∀ a b, 1 ≤ a → a ≤ 4 → 1 ≤ b → b ≤ 4 → size (pAB a b kk) = N := by
    intro a b ha1 ha4 hb1 hb4
    have ha : a = 1 ∨ a = 2 ∨ a = 3 ∨ a = 4 := by omega
    have hb : b = 1 ∨ b = 2 ∨ b = 3 ∨ b = 4 := by omega
    rcases ha with rfl | rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl | rfl <;> (unfold size pAB ind; simp; omega)
  have pAB_optN : ∀ a b, 1 ≤ a → a ≤ 4 → 1 ≤ b → b ≤ 4 → a + b ≥ 4 → opt_nat (pAB a b kk) = a + b := by
    intro a b ha1 ha4 hb1 hb4 hab
    have hkkp : 0 < kk := by omega
    have ha : a = 1 ∨ a = 2 ∨ a = 3 ∨ a = 4 := by omega
    have hb : b = 1 ∨ b = 2 ∨ b = 3 ∨ b = 4 := by omega
    rcases ha with rfl | rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl | rfl <;> (unfold opt_nat topV pAB ind; simp [hkkp]; try omega)
  have pS_sz : ∀ v, v = 1 ∨ v = 2 ∨ v = 3 → size (pS v) = 2 := by
    intro v hv; rcases hv with rfl | rfl | rfl <;> decide
  have pS_opt : ∀ v, v = 1 ∨ v = 2 ∨ v = 3 → opt_nat (pS v) = 4 := by
    intro v hv; rcases hv with rfl | rfl | rfl <;> decide

  -- Extract strict exceedance thresholds on the 9 welfare profiles
  rcases hev (pAB 1 4 kk) (by rw [pAB_sz 1 4 (by omega) (by omega) (by omega) (by omega)]; omega)
      (by rw [pAB_sz 1 4 (by omega) (by omega) (by omega) (by omega)]; omega) with ⟨eA1, KeA1, heA1p, hEA1⟩
  rcases hev (pAB 2 4 kk) (by rw [pAB_sz 2 4 (by omega) (by omega) (by omega) (by omega)]; omega)
      (by rw [pAB_sz 2 4 (by omega) (by omega) (by omega) (by omega)]; omega) with ⟨eA2, KeA2, heA2p, hEA2⟩
  rcases hev (pAB 3 4 kk) (by rw [pAB_sz 3 4 (by omega) (by omega) (by omega) (by omega)]; omega)
      (by rw [pAB_sz 3 4 (by omega) (by omega) (by omega) (by omega)]; omega) with ⟨eA3, KeA3, heA3p, hEA3⟩
  rcases hev (pAB 4 1 kk) (by rw [pAB_sz 4 1 (by omega) (by omega) (by omega) (by omega)]; omega)
      (by rw [pAB_sz 4 1 (by omega) (by omega) (by omega) (by omega)]; omega) with ⟨eB1, KeB1, heB1p, hEB1⟩
  rcases hev (pAB 4 2 kk) (by rw [pAB_sz 4 2 (by omega) (by omega) (by omega) (by omega)]; omega)
      (by rw [pAB_sz 4 2 (by omega) (by omega) (by omega) (by omega)]; omega) with ⟨eB2, KeB2, heB2p, hEB2⟩
  rcases hev (pAB 4 3 kk) (by rw [pAB_sz 4 3 (by omega) (by omega) (by omega) (by omega)]; omega)
      (by rw [pAB_sz 4 3 (by omega) (by omega) (by omega) (by omega)]; omega) with ⟨eB3, KeB3, heB3p, hEB3⟩
  rcases hev (pS 1) (by rw [pS_sz 1 (by omega)]; omega) (by rw [pS_sz 1 (by omega)]; omega) with ⟨eS1, KeS1, heS1p, hES1⟩
  rcases hev (pS 2) (by rw [pS_sz 2 (by omega)]; omega) (by rw [pS_sz 2 (by omega)]; omega) with ⟨eS2, KeS2, heS2p, hES2⟩
  rcases hev (pS 3) (by rw [pS_sz 3 (by omega)]; omega) (by rw [pS_sz 3 (by omega)]; omega) with ⟨eS3, KeS3, heS3p, hES3⟩

  let es : List Nat := [eA1, eA2, eA3, eB1, eB2, eB3, eS1, eS2, eS3]
  let emax := listMax es
  let tN : Nat := 2 ^ (N - 3)
  let E : Nat := emax * (44 + 124 * tN) * (62 + 260 * tN) + 1
  have hE_pos : E ≥ 1 := by omega

  -- Uniform K for the finite FNP chain pCh 0 -> ... -> pCh (N-3)
  have hchain_K : ∀ m : Nat, (∀ j, j < m → ∃ K, ∀ k ≥ K,
      E * ((j + 2) * (2 * 4 * M.X (pCh (j + 1)) 3 4 k) + (j + 3) * M.Pay (pCh j) 3 4 k) ≤
      E * ((j + 3) * (4 * M.X (pCh j) 3 4 k) + (j + 2) * (2 * M.Pay (pCh (j + 1)) 3 4 k)) + k) →
      ∃ K : Nat, ∀ j, j < m → ∀ k ≥ K,
        E * ((j + 2) * (2 * 4 * M.X (pCh (j + 1)) 3 4 k) + (j + 3) * M.Pay (pCh j) 3 4 k) ≤
        E * ((j + 3) * (4 * M.X (pCh j) 3 4 k) + (j + 2) * (2 * M.Pay (pCh (j + 1)) 3 4 k)) + k := by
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

  have hdev_ch : ∀ j, IsDev2 (pCh j) 3 4 3 4 3 4 (pCh (j + 1)) := by
    intro j x y; unfold pCh ind
    by_cases h : x = 3 ∧ y = 4
    · rcases h with ⟨rfl, rfl⟩; simp
    · simp [h]
  have hch_all : ∃ Kch : Nat, ∀ j, j < N - 3 → ∀ k ≥ Kch,
      E * ((j + 2) * (2 * 4 * M.X (pCh (j + 1)) 3 4 k) + (j + 3) * M.Pay (pCh j) 3 4 k) ≤
      E * ((j + 3) * (4 * M.X (pCh j) 3 4 k) + (j + 2) * (2 * M.Pay (pCh (j + 1)) 3 4 k)) + k := by
    apply hchain_K (N - 3)
    intro j _
    have hpj : pCh j 3 4 = j + 2 := by unfold pCh ind; simp
    have hpj1 : pCh (j + 1) 3 4 = j + 3 := by unfold pCh ind; simp
    have hax := hM.fnpSame (pCh j) (pCh (j + 1)) 3 4 3 4 (by unfold grid; omega) (by unfold grid; omega)
      (by rw [hpj]; omega) (hdev_ch j) E
    rw [hpj, hpj1] at hax
    simpa [covvN] using hax
  rcases hch_all with ⟨Kch, hKch⟩

  -- FNP chain end: pCh (N - 3) -> pAB 4 4 kk
  have hdev_end : IsDev2 (pCh (N - 3)) 3 4 1 4 2 4 (pAB 4 4 kk) := by
    intro x y; unfold pCh pAB ind
    by_cases h1 : x = 1 ∧ y = 4
    · rcases h1 with ⟨rfl, rfl⟩; simp
    · by_cases h2 : x = 2 ∧ y = 4
      · rcases h2 with ⟨rfl, rfl⟩; simp
      · by_cases h3 : x = 3 ∧ y = 4
        · rcases h3 with ⟨rfl, rfl⟩; simp; omega
        · simp [h1, h2, h3]
  have hpCh_end : pCh (N - 3) 3 4 = N - 1 := by unfold pCh ind; simp; omega
  have hpAB_A : pAB 4 4 kk 1 4 = 1 := by unfold pAB ind; simp
  have hpAB_B : pAB 4 4 kk 2 4 = 1 := by unfold pAB ind; simp
  rcases hM.fnpDiff (pCh (N - 3)) (pAB 4 4 kk) 3 4 1 4 2 4
      (by unfold grid; omega) (by unfold grid; omega) (by unfold grid; omega)
      (by rw [hpCh_end]; omega) (by decide) hdev_end E with ⟨Kend, hKend⟩

  -- Helper IsDev1 lemmas
  have dev_A : ∀ v1 v2 : Nat, v1 ≠ v2 → IsDev1 (pAB v2 4 kk) 1 v2 1 v1 (pAB v1 4 kk) := by
    intro v1 v2 hne x y; unfold pAB ind
    by_cases c1 : x = 1 ∧ y = v2
    · rcases c1 with ⟨rfl, rfl⟩; simp [Ne.symm hne]
    · by_cases c2 : x = 1 ∧ y = v1
      · rcases c2 with ⟨rfl, rfl⟩; simp [hne]
      · simp [c1, c2]
  have dev_B : ∀ v1 v2 : Nat, v1 ≠ v2 → IsDev1 (pAB 4 v2 kk) 2 v2 2 v1 (pAB 4 v1 kk) := by
    intro v1 v2 hne x y; unfold pAB ind
    by_cases c1 : x = 2 ∧ y = v2
    · rcases c1 with ⟨rfl, rfl⟩; simp [Ne.symm hne]
    · by_cases c2 : x = 2 ∧ y = v1
      · rcases c2 with ⟨rfl, rfl⟩; simp [hne]
      · simp [c1, c2]
  have dev_S : ∀ v1 v2 : Nat, v1 ≠ v2 → IsDev1 (pS v1) 1 v1 1 v2 (pS v2) := by
    intro v1 v2 hne x y; unfold pS ind
    by_cases c1 : x = 1 ∧ y = v1
    · rcases c1 with ⟨rfl, rfl⟩; simp [hne]
    · by_cases c2 : x = 1 ∧ y = v2
      · rcases c2 with ⟨rfl, rfl⟩; simp [Ne.symm hne]
      · simp [c1, c2]
  have dev_S3c : IsDev1 (pS 3) 1 3 3 4 (pCh 0) := by
    intro x y; unfold pS pCh ind
    by_cases c1 : x = 1 ∧ y = 3
    · rcases c1 with ⟨rfl, rfl⟩; simp
    · by_cases c2 : x = 3 ∧ y = 4
      · rcases c2 with ⟨rfl, rfl⟩; simp
      · simp [c1, c2]

  -- Collect remaining finite K thresholds at precision E
  rcases hM.feas (pAB 1 4 kk) E with ⟨KfA1, hKfA1⟩
  rcases hM.feas (pAB 2 4 kk) E with ⟨KfA2, hKfA2⟩
  rcases hM.feas (pAB 3 4 kk) E with ⟨KfA3, hKfA3⟩
  rcases hM.feas (pAB 4 1 kk) E with ⟨KfB1, hKfB1⟩
  rcases hM.feas (pAB 4 2 kk) E with ⟨KfB2, hKfB2⟩
  rcases hM.feas (pAB 4 3 kk) E with ⟨KfB3, hKfB3⟩
  rcases hM.feas (pAB 4 4 kk) E with ⟨Kf4, hKf4⟩
  rcases hM.feas (pS 1) E with ⟨KfS1, hKfS1⟩
  rcases hM.feas (pS 2) E with ⟨KfS2, hKfS2⟩
  rcases hM.feas (pS 3) E with ⟨KfS3, hKfS3⟩
  rcases hM.feas (pCh 0) E with ⟨Kfc, hKfc⟩
  rcases hM.yA (pAB 1 4 kk) 1 E with ⟨KyA1, hKyA1⟩
  rcases hM.yA (pAB 2 4 kk) 2 E with ⟨KyA2, hKyA2⟩
  rcases hM.yA (pAB 3 4 kk) 3 E with ⟨KyA3, hKyA3⟩
  rcases hM.yB (pAB 4 1 kk) 1 E with ⟨KyB1, hKyB1⟩
  rcases hM.yB (pAB 4 2 kk) 2 E with ⟨KyB2, hKyB2⟩
  rcases hM.yB (pAB 4 3 kk) 3 E with ⟨KyB3, hKyB3⟩
  rcases hM.ir (pAB 1 4 kk) 1 1 E with ⟨KirA1, hKirA1⟩
  rcases hM.ir (pAB 4 1 kk) 2 1 E with ⟨KirB1, hKirB1⟩
  rcases hM.dsic (pAB 2 4 kk) (pAB 1 4 kk) 1 2 1 1 (by unfold grid; omega) (by unfold grid; omega)
      (by unfold pAB ind; simp) (dev_A 1 2 (by omega)) E with ⟨KdA21, hKdA21⟩
  rcases hM.dsic (pAB 3 4 kk) (pAB 2 4 kk) 1 3 1 2 (by unfold grid; omega) (by unfold grid; omega)
      (by unfold pAB ind; simp) (dev_A 2 3 (by omega)) E with ⟨KdA32, hKdA32⟩
  rcases hM.dsic (pAB 4 4 kk) (pAB 3 4 kk) 1 4 1 3 (by unfold grid; omega) (by unfold grid; omega)
      (by unfold pAB ind; simp) (dev_A 3 4 (by omega)) E with ⟨KdA43, hKdA43⟩
  rcases hM.dsic (pAB 4 2 kk) (pAB 4 1 kk) 2 2 2 1 (by unfold grid; omega) (by unfold grid; omega)
      (by unfold pAB ind; simp) (dev_B 1 2 (by omega)) E with ⟨KdB21, hKdB21⟩
  rcases hM.dsic (pAB 4 3 kk) (pAB 4 2 kk) 2 3 2 2 (by unfold grid; omega) (by unfold grid; omega)
      (by unfold pAB ind; simp) (dev_B 2 3 (by omega)) E with ⟨KdB32, hKdB32⟩
  rcases hM.dsic (pAB 4 4 kk) (pAB 4 3 kk) 2 4 2 3 (by unfold grid; omega) (by unfold grid; omega)
      (by unfold pAB ind; simp) (dev_B 3 4 (by omega)) E with ⟨KdB43, hKdB43⟩
  rcases hM.dsic (pS 1) (pS 2) 1 1 1 2 (by unfold grid; omega) (by unfold grid; omega)
      (by decide) (dev_S 1 2 (by omega)) E with ⟨KdS12, hKdS12⟩
  rcases hM.dsic (pS 2) (pS 3) 1 2 1 3 (by unfold grid; omega) (by unfold grid; omega)
      (by decide) (dev_S 2 3 (by omega)) E with ⟨KdS23, hKdS23⟩
  rcases hM.dsic (pS 3) (pCh 0) 1 3 3 4 (by unfold grid; omega) (by unfold grid; omega)
      (by decide) dev_S3c E with ⟨KdS3c, hKdS3c⟩

  let ks : List Nat := [1, KeA1, KeA2, KeA3, KeB1, KeB2, KeB3, KeS1, KeS2, KeS3, Kch, Kend,
    KfA1, KfA2, KfA3, KfB1, KfB2, KfB3, Kf4, KfS1, KfS2, KfS3, Kfc,
    KyA1, KyA2, KyA3, KyB1, KyB2, KyB3, KirA1, KirB1,
    KdA21, KdA32, KdA43, KdB21, KdB32, KdB43, KdS12, KdS23, KdS3c]
  let k := listMax ks
  have hk_pos : k ≥ 1 := le_listMax (by simp [ks])

  -- Reduce sumVN on pAB a b kk
  have pAB_r : ∀ a b, 1 ≤ a → a ≤ 4 → 1 ≤ b → b ≤ 4 →
      sumVN (fun v => M.X (pAB a b kk) 1 v k) = M.X (pAB a b kk) 1 a k ∧
      sumVN (fun v => M.X (pAB a b kk) 2 v k) = M.X (pAB a b kk) 2 b k ∧
      sumVN (fun v => M.X (pAB a b kk) 3 v k) = M.X (pAB a b kk) 3 4 k ∧
      sumVN (fun x => sumVN (fun y => M.Y (pAB a b kk) x y k)) = M.Y (pAB a b kk) a b k ∧
      sumVN (fun y => M.Y (pAB a b kk) a y k) = M.Y (pAB a b kk) a b k ∧
      sumVN (fun x => M.Y (pAB a b kk) x b k) = M.Y (pAB a b kk) a b k ∧
      W_real M (pAB a b kk) k = a * M.X (pAB a b kk) 1 a k + b * M.X (pAB a b kk) 2 b k + 4 * M.X (pAB a b kk) 3 4 k := by
    intro a b ha1 ha4 hb1 hb4
    have hP1 : ∀ v, v ≠ a → pAB a b kk 1 v = 0 := by intro v hv; unfold pAB ind; simp [hv]
    have hP2 : ∀ v, v ≠ b → pAB a b kk 2 v = 0 := by intro v hv; unfold pAB ind; simp [hv]
    have hP3 : ∀ v, v ≠ 4 → pAB a b kk 3 v = 0 := by intro v hv; unfold pAB ind; simp [hv]
    have zx : ∀ m v, pAB a b kk m v = 0 → M.X (pAB a b kk) m v k = 0 := fun m v h => (hM.supp _ m v h k).1
    have zy : ∀ x y, pAB a b kk 1 x = 0 ∨ pAB a b kk 2 y = 0 → M.Y (pAB a b kk) x y k = 0 := fun x y h => hM.ysupp _ x y h k
    have sX1 := sumVN_eq_of_zero (f := fun v => M.X (pAB a b kk) 1 v k) a (fun h => zx 1 1 (hP1 1 (Ne.symm h))) (fun h => zx 1 2 (hP1 2 (Ne.symm h))) (fun h => zx 1 3 (hP1 3 (Ne.symm h))) (fun h => zx 1 4 (hP1 4 (Ne.symm h))) ⟨ha1, ha4⟩
    have sX2 := sumVN_eq_of_zero (f := fun v => M.X (pAB a b kk) 2 v k) b (fun h => zx 2 1 (hP2 1 (Ne.symm h))) (fun h => zx 2 2 (hP2 2 (Ne.symm h))) (fun h => zx 2 3 (hP2 3 (Ne.symm h))) (fun h => zx 2 4 (hP2 4 (Ne.symm h))) ⟨hb1, hb4⟩
    have sX3 := sumVN_eq_of_zero (f := fun v => M.X (pAB a b kk) 3 v k) 4 (fun h => zx 3 1 (hP3 1 (by omega))) (fun h => zx 3 2 (hP3 2 (by omega))) (fun h => zx 3 3 (hP3 3 (by omega))) (fun h => zx 3 4 (hP3 4 (by omega))) ⟨by omega, by omega⟩
    have sYa := sumVN_eq_of_zero (f := fun y => M.Y (pAB a b kk) a y k) b (fun h => zy a 1 (Or.inr (hP2 1 (Ne.symm h)))) (fun h => zy a 2 (Or.inr (hP2 2 (Ne.symm h)))) (fun h => zy a 3 (Or.inr (hP2 3 (Ne.symm h)))) (fun h => zy a 4 (Or.inr (hP2 4 (Ne.symm h)))) ⟨hb1, hb4⟩
    have sYb := sumVN_eq_of_zero (f := fun x => M.Y (pAB a b kk) x b k) a (fun h => zy 1 b (Or.inl (hP1 1 (Ne.symm h)))) (fun h => zy 2 b (Or.inl (hP1 2 (Ne.symm h)))) (fun h => zy 3 b (Or.inl (hP1 3 (Ne.symm h)))) (fun h => zy 4 b (Or.inl (hP1 4 (Ne.symm h)))) ⟨ha1, ha4⟩
    have sY : sumVN (fun x => sumVN (fun y => M.Y (pAB a b kk) x y k)) = M.Y (pAB a b kk) a b k := by
      have hr : ∀ x, x ≠ a → sumVN (fun y => M.Y (pAB a b kk) x y k) = 0 := fun x hx =>
        sumVN_zero (f := fun y => M.Y (pAB a b kk) x y k) (zy x 1 (Or.inl (hP1 x hx))) (zy x 2 (Or.inl (hP1 x hx))) (zy x 3 (Or.inl (hP1 x hx))) (zy x 4 (Or.inl (hP1 x hx)))
      rw [sumVN_eq_of_zero (f := fun x => sumVN (fun y => M.Y (pAB a b kk) x y k)) a (fun h => hr 1 (Ne.symm h)) (fun h => hr 2 (Ne.symm h)) (fun h => hr 3 (Ne.symm h)) (fun h => hr 4 (Ne.symm h)) ⟨ha1, ha4⟩, sYa]
    have sW1 := sumVN_eq_of_zero (f := fun v => v * M.X (pAB a b kk) 1 v k) a (fun h => by rw [zx 1 1 (hP1 1 (Ne.symm h))]) (fun h => by rw [zx 1 2 (hP1 2 (Ne.symm h))]) (fun h => by rw [zx 1 3 (hP1 3 (Ne.symm h))]) (fun h => by rw [zx 1 4 (hP1 4 (Ne.symm h))]) ⟨ha1, ha4⟩
    have sW2 := sumVN_eq_of_zero (f := fun v => v * M.X (pAB a b kk) 2 v k) b (fun h => by rw [zx 2 1 (hP2 1 (Ne.symm h))]) (fun h => by rw [zx 2 2 (hP2 2 (Ne.symm h))]) (fun h => by rw [zx 2 3 (hP2 3 (Ne.symm h))]) (fun h => by rw [zx 2 4 (hP2 4 (Ne.symm h))]) ⟨hb1, hb4⟩
    have sW3 := sumVN_eq_of_zero (f := fun v => v * M.X (pAB a b kk) 3 v k) 4 (fun h => by rw [zx 3 1 (hP3 1 (by omega))]) (fun h => by rw [zx 3 2 (hP3 2 (by omega))]) (fun h => by rw [zx 3 3 (hP3 3 (by omega))]) (fun h => by rw [zx 3 4 (hP3 4 (by omega))]) ⟨by omega, by omega⟩
    exact ⟨sX1, sX2, sX3, sY, sYa, sYb, by unfold W_real; rw [sW1, sW2, sW3]⟩

  have rA1 := pAB_r 1 4 (by omega) (by omega) (by omega) (by omega)
  have rA2 := pAB_r 2 4 (by omega) (by omega) (by omega) (by omega)
  have rA3 := pAB_r 3 4 (by omega) (by omega) (by omega) (by omega)
  have rB1 := pAB_r 4 1 (by omega) (by omega) (by omega) (by omega)
  have rB2 := pAB_r 4 2 (by omega) (by omega) (by omega) (by omega)
  have rB3 := pAB_r 4 3 (by omega) (by omega) (by omega) (by omega)
  have r44 := pAB_r 4 4 (by omega) (by omega) (by omega) (by omega)

  let D : Int := (E : Int) * (k : Int)
  let δ : Int := (k : Int)
  let sc (n : Nat) : Int := (E : Int) * (n : Int)
  let qAB1 := sc (M.Y (pAB 1 4 kk) 1 4 k); let qA1 := sc (M.X (pAB 1 4 kk) 1 1 k) - qAB1
  let qB1 := sc (M.X (pAB 1 4 kk) 2 4 k) - qAB1; let qG1 := sc (M.X (pAB 1 4 kk) 3 4 k); let pA1 := sc (M.Pay (pAB 1 4 kk) 1 1 k)
  let qAB2 := sc (M.Y (pAB 2 4 kk) 2 4 k); let qA2 := sc (M.X (pAB 2 4 kk) 1 2 k) - qAB2
  let qB2 := sc (M.X (pAB 2 4 kk) 2 4 k) - qAB2; let qG2 := sc (M.X (pAB 2 4 kk) 3 4 k); let pA2 := sc (M.Pay (pAB 2 4 kk) 1 2 k)
  let qAB3 := sc (M.Y (pAB 3 4 kk) 3 4 k); let qA3 := sc (M.X (pAB 3 4 kk) 1 3 k) - qAB3
  let qB3 := sc (M.X (pAB 3 4 kk) 2 4 k) - qAB3; let qG3 := sc (M.X (pAB 3 4 kk) 3 4 k); let pA3 := sc (M.Pay (pAB 3 4 kk) 1 3 k)
  let rAB1 := sc (M.Y (pAB 4 1 kk) 4 1 k); let rA1v := sc (M.X (pAB 4 1 kk) 1 4 k) - rAB1
  let rB1v := sc (M.X (pAB 4 1 kk) 2 1 k) - rAB1; let rG1 := sc (M.X (pAB 4 1 kk) 3 4 k); let pB1 := sc (M.Pay (pAB 4 1 kk) 2 1 k)
  let rAB2 := sc (M.Y (pAB 4 2 kk) 4 2 k); let rA2v := sc (M.X (pAB 4 2 kk) 1 4 k) - rAB2
  let rB2v := sc (M.X (pAB 4 2 kk) 2 2 k) - rAB2; let rG2 := sc (M.X (pAB 4 2 kk) 3 4 k); let pB2 := sc (M.Pay (pAB 4 2 kk) 2 2 k)
  let rAB3 := sc (M.Y (pAB 4 3 kk) 4 3 k); let rA3v := sc (M.X (pAB 4 3 kk) 1 4 k) - rAB3
  let rB3v := sc (M.X (pAB 4 3 kk) 2 3 k) - rAB3; let rG3 := sc (M.X (pAB 4 3 kk) 3 4 k); let pB3 := sc (M.Pay (pAB 4 3 kk) 2 3 k)
  let qAB4 := sc (M.Y (pAB 4 4 kk) 4 4 k); let qA4 := sc (M.X (pAB 4 4 kk) 1 4 k) - qAB4
  let qB4 := sc (M.X (pAB 4 4 kk) 2 4 k) - qAB4; let qG4 := sc (M.X (pAB 4 4 kk) 3 4 k)
  let pA4 := sc (M.Pay (pAB 4 4 kk) 1 4 k); let pB4 := sc (M.Pay (pAB 4 4 kk) 2 4 k)
  let s1 := sc (M.X (pS 1) 1 1 k); let g1 := sc (M.X (pS 1) 3 4 k); let ps1 := sc (M.Pay (pS 1) 1 1 k)
  let s2 := sc (M.X (pS 2) 1 2 k); let g2 := sc (M.X (pS 2) 3 4 k); let ps2 := sc (M.Pay (pS 2) 1 2 k)
  let s3 := sc (M.X (pS 3) 1 3 k); let g3 := sc (M.X (pS 3) 3 4 k); let ps3 := sc (M.Pay (pS 3) 1 3 k)
  let qG_ch2 := sc (M.X (pCh 0) 3 4 k); let PG2 := sc (M.Pay (pCh 0) 3 4 k)

  let μ : Int := ((44 + 124 * (2 ^ (N - 3) : Int)) * (62 + 260 * (2 ^ (N - 3) : Int))) * (k : Int) + 1
  have hcast_t : ((tN : Nat) : Int) = (2 ^ (N - 3) : Int) := by dsimp only [tN]; simp
  have hcast_den : ((U4_den_nat N : Nat) : Int) = 44 + 124 * (2 ^ (N - 3) : Int) := by unfold U4_den_nat; simp
  have hcast_num : ((U4_num_nat N : Nat) : Int) = 47 + 112 * (2 ^ (N - 3) : Int) := by unfold U4_num_nat; simp

  have hlift_eff : ∀ (P : Prof) (e_i optV : Nat), e_i ≥ 1 → e_i ≤ emax → opt_nat P = optV →
      e_i * (U4_den_nat N * W_real M P k) > e_i * (U4_num_nat N * opt_nat P * k) + k →
      (44 + 124 * (2 ^ (N - 3) : Int)) * sc (W_real M P k) ≥
        (47 + 112 * (2 ^ (N - 3) : Int)) * (optV : Int) * D + μ := by
    intro P e_i optV hep hele hopt hgt
    rw [hopt] at hgt
    have hmulE : E * (e_i * (U4_den_nat N * W_real M P k)) ≥ E * (e_i * (U4_num_nat N * optV * k) + k) :=
      Nat.mul_le_mul_left E (Nat.le_of_lt hgt)
    have hEge : E ≥ e_i * ((44 + 124 * tN) * (62 + 260 * tN)) + 1 := by
      have hm : e_i * ((44 + 124 * tN) * (62 + 260 * tN)) ≤ emax * ((44 + 124 * tN) * (62 + 260 * tN)) :=
        Nat.mul_le_mul_right _ hele
      dsimp only [E]; rw [Nat.mul_assoc emax]; omega
    have hEk : E * k ≥ e_i * ((44 + 124 * tN) * (62 + 260 * tN) * k) + k := by
      have hm := Nat.mul_le_mul_right k hEge
      rw [Nat.add_mul, Nat.one_mul, Nat.mul_assoc] at hm; exact hm
    have hstep1 : e_i * (U4_den_nat N * (E * W_real M P k)) ≥
        e_i * (U4_num_nat N * optV * (E * k) + (44 + 124 * tN) * (62 + 260 * tN) * k) + k := by
      have eL : E * (e_i * (U4_den_nat N * W_real M P k)) = e_i * (U4_den_nat N * (E * W_real M P k)) := by ac_rfl
      have eR : E * (e_i * (U4_num_nat N * optV * k) + k) = e_i * (U4_num_nat N * optV * (E * k)) + E * k := by
        rw [Nat.mul_add]; congr 1; ac_rfl
      rw [eL, eR] at hmulE
      rw [Nat.mul_add]; omega
    have hstrict : e_i * (U4_den_nat N * (E * W_real M P k)) >
        e_i * (U4_num_nat N * optV * (E * k) + (44 + 124 * tN) * (62 + 260 * tN) * k) := by omega
    have hnat : U4_den_nat N * (E * W_real M P k) ≥
        U4_num_nat N * optV * (E * k) + (44 + 124 * tN) * (62 + 260 * tN) * k + 1 := by
      have := Nat.lt_of_mul_lt_mul_left hstrict; omega
    have hint : ((U4_den_nat N * (E * W_real M P k) : Nat) : Int) ≥
        ((U4_num_nat N * optV * (E * k) + ((44 + 124 * tN) * (62 + 260 * tN)) * k + 1 : Nat) : Int) := by omega
    simp only [Int.natCast_add, Int.natCast_mul] at hint
    rw [hcast_den, hcast_num, hcast_t] at hint
    dsimp only [sc, D, μ]
    exact hint

  -- Helper for sc(a*x + b*y + 4*z)
  have sc_lin3 : ∀ (a b x y z : Nat),
      sc (a * x + b * y + 4 * z) = (a : Int) * sc x + (b : Int) * sc y + 4 * sc z := by
    intro a b x y z; dsimp only [sc]
    simp only [Int.natCast_add, Int.natCast_mul, Int.mul_add]
    have h4 : ((4 : Nat) : Int) = 4 := rfl; rw [h4]
    have c1 : (E : Int) * ((a : Int) * (x : Int)) = (a : Int) * ((E : Int) * (x : Int)) := by ac_rfl
    have c2 : (E : Int) * ((b : Int) * (y : Int)) = (b : Int) * ((E : Int) * (y : Int)) := by ac_rfl
    have c3 : (E : Int) * (4 * (z : Int)) = 4 * ((E : Int) * (z : Int)) := by ac_rfl
    omega

  -- Efficiency inequalities for the 6 bottom profiles
  have heffA1 : (44 + 124 * (2 ^ (N - 3) : Int)) * (1 * qA1 + 4 * qB1 + 5 * qAB1 + 4 * qG1) ≥
      (47 + 112 * (2 ^ (N - 3) : Int)) * 5 * D + μ := by
    have h := hlift_eff (pAB 1 4 kk) eA1 5 heA1p (le_listMax (by simp [es])) (pAB_optN 1 4 (by omega) (by omega) (by omega) (by omega) (by omega)) (hEA1 k (le_listMax (by simp [ks])))
    have hw : sc (W_real M (pAB 1 4 kk) k) = 1 * qA1 + 4 * qB1 + 5 * qAB1 + 4 * qG1 := by
      rw [rA1.2.2.2.2.2.2, sc_lin3]; dsimp only [qA1, qB1, qAB1, qG1]; omega
    rw [← hw]; exact h
  have heffA2 : (44 + 124 * (2 ^ (N - 3) : Int)) * (2 * qA2 + 4 * qB2 + 6 * qAB2 + 4 * qG2) ≥
      (47 + 112 * (2 ^ (N - 3) : Int)) * 6 * D + μ := by
    have h := hlift_eff (pAB 2 4 kk) eA2 6 heA2p (le_listMax (by simp [es])) (pAB_optN 2 4 (by omega) (by omega) (by omega) (by omega) (by omega)) (hEA2 k (le_listMax (by simp [ks])))
    have hw : sc (W_real M (pAB 2 4 kk) k) = 2 * qA2 + 4 * qB2 + 6 * qAB2 + 4 * qG2 := by
      rw [rA2.2.2.2.2.2.2, sc_lin3]; dsimp only [qA2, qB2, qAB2, qG2]; omega
    rw [← hw]; exact h
  have heffA3 : (44 + 124 * (2 ^ (N - 3) : Int)) * (3 * qA3 + 4 * qB3 + 7 * qAB3 + 4 * qG3) ≥
      (47 + 112 * (2 ^ (N - 3) : Int)) * 7 * D + μ := by
    have h := hlift_eff (pAB 3 4 kk) eA3 7 heA3p (le_listMax (by simp [es])) (pAB_optN 3 4 (by omega) (by omega) (by omega) (by omega) (by omega)) (hEA3 k (le_listMax (by simp [ks])))
    have hw : sc (W_real M (pAB 3 4 kk) k) = 3 * qA3 + 4 * qB3 + 7 * qAB3 + 4 * qG3 := by
      rw [rA3.2.2.2.2.2.2, sc_lin3]; dsimp only [qA3, qB3, qAB3, qG3]; omega
    rw [← hw]; exact h
  have heffB1 : (44 + 124 * (2 ^ (N - 3) : Int)) * (4 * rA1v + 1 * rB1v + 5 * rAB1 + 4 * rG1) ≥
      (47 + 112 * (2 ^ (N - 3) : Int)) * 5 * D + μ := by
    have h := hlift_eff (pAB 4 1 kk) eB1 5 heB1p (le_listMax (by simp [es])) (pAB_optN 4 1 (by omega) (by omega) (by omega) (by omega) (by omega)) (hEB1 k (le_listMax (by simp [ks])))
    have hw : sc (W_real M (pAB 4 1 kk) k) = 4 * rA1v + 1 * rB1v + 5 * rAB1 + 4 * rG1 := by
      rw [rB1.2.2.2.2.2.2, sc_lin3]; dsimp only [rA1v, rB1v, rAB1, rG1]; omega
    rw [← hw]; exact h
  have heffB2 : (44 + 124 * (2 ^ (N - 3) : Int)) * (4 * rA2v + 2 * rB2v + 6 * rAB2 + 4 * rG2) ≥
      (47 + 112 * (2 ^ (N - 3) : Int)) * 6 * D + μ := by
    have h := hlift_eff (pAB 4 2 kk) eB2 6 heB2p (le_listMax (by simp [es])) (pAB_optN 4 2 (by omega) (by omega) (by omega) (by omega) (by omega)) (hEB2 k (le_listMax (by simp [ks])))
    have hw : sc (W_real M (pAB 4 2 kk) k) = 4 * rA2v + 2 * rB2v + 6 * rAB2 + 4 * rG2 := by
      rw [rB2.2.2.2.2.2.2, sc_lin3]; dsimp only [rA2v, rB2v, rAB2, rG2]; omega
    rw [← hw]; exact h
  have heffB3 : (44 + 124 * (2 ^ (N - 3) : Int)) * (4 * rA3v + 3 * rB3v + 7 * rAB3 + 4 * rG3) ≥
      (47 + 112 * (2 ^ (N - 3) : Int)) * 7 * D + μ := by
    have h := hlift_eff (pAB 4 3 kk) eB3 7 heB3p (le_listMax (by simp [es])) (pAB_optN 4 3 (by omega) (by omega) (by omega) (by omega) (by omega)) (hEB3 k (le_listMax (by simp [ks])))
    have hw : sc (W_real M (pAB 4 3 kk) k) = 4 * rA3v + 3 * rB3v + 7 * rAB3 + 4 * rG3 := by
      rw [rB3.2.2.2.2.2.2, sc_lin3]; dsimp only [rA3v, rB3v, rAB3, rG3]; omega
    rw [← hw]; exact h

  -- Reduce pS v (v = 1, 2, 3) and pCh 0 sums
  have pS_r : ∀ v : Nat, 1 ≤ v → v ≤ 3 →
      sumVN (fun y => M.X (pS v) 1 y k) = M.X (pS v) 1 v k ∧
      sumVN (fun y => M.X (pS v) 2 y k) = 0 ∧
      sumVN (fun y => M.X (pS v) 3 y k) = M.X (pS v) 3 4 k ∧
      sumVN (fun a => sumVN (fun b => M.Y (pS v) a b k)) = 0 ∧
      W_real M (pS v) k = v * M.X (pS v) 1 v k + 4 * M.X (pS v) 3 4 k := by
    intro v hv1 hv3
    have h1 : ∀ y, y ≠ v → pS v 1 y = 0 := fun y hy => by unfold pS ind; simp [hy]
    have h2 : ∀ y, pS v 2 y = 0 := fun y => by unfold pS ind; simp
    have h3 : ∀ y, y ≠ 4 → pS v 3 y = 0 := fun y hy => by unfold pS ind; simp [hy]
    have zx : ∀ m y, pS v m y = 0 → M.X (pS v) m y k = 0 := fun m y h => (hM.supp _ m y h k).1
    have zy : ∀ a b, M.Y (pS v) a b k = 0 := fun a b => hM.ysupp _ a b (Or.inr (h2 b)) k
    have sX1 := sumVN_eq_of_zero (f := fun y => M.X (pS v) 1 y k) v (fun h => zx 1 1 (h1 1 (Ne.symm h))) (fun h => zx 1 2 (h1 2 (Ne.symm h))) (fun h => zx 1 3 (h1 3 (Ne.symm h))) (fun h => zx 1 4 (h1 4 (Ne.symm h))) ⟨hv1, by omega⟩
    have sX2 := sumVN_zero (f := fun y => M.X (pS v) 2 y k) (zx 2 1 (h2 1)) (zx 2 2 (h2 2)) (zx 2 3 (h2 3)) (zx 2 4 (h2 4))
    have sX3 := sumVN_eq_of_zero (f := fun y => M.X (pS v) 3 y k) 4 (fun h => zx 3 1 (h3 1 (by omega))) (fun h => zx 3 2 (h3 2 (by omega))) (fun h => zx 3 3 (h3 3 (by omega))) (fun h => zx 3 4 (h3 4 (by omega))) ⟨by omega, by omega⟩
    have sY : sumVN (fun a => sumVN (fun b => M.Y (pS v) a b k)) = 0 :=
      sumVN_zero (sumVN_zero (zy 1 1) (zy 1 2) (zy 1 3) (zy 1 4))
                 (sumVN_zero (zy 2 1) (zy 2 2) (zy 2 3) (zy 2 4))
                 (sumVN_zero (zy 3 1) (zy 3 2) (zy 3 3) (zy 3 4))
                 (sumVN_zero (zy 4 1) (zy 4 2) (zy 4 3) (zy 4 4))
    have sW1 := sumVN_eq_of_zero (f := fun y => y * M.X (pS v) 1 y k) v (fun h => by rw [zx 1 1 (h1 1 (Ne.symm h))]) (fun h => by rw [zx 1 2 (h1 2 (Ne.symm h))]) (fun h => by rw [zx 1 3 (h1 3 (Ne.symm h))]) (fun h => by rw [zx 1 4 (h1 4 (Ne.symm h))]) ⟨hv1, by omega⟩
    have sW2 := sumVN_zero (f := fun y => y * M.X (pS v) 2 y k) (by rw [zx 2 1 (h2 1)]) (by rw [zx 2 2 (h2 2)]) (by rw [zx 2 3 (h2 3)]) (by rw [zx 2 4 (h2 4)])
    have sW3 := sumVN_eq_of_zero (f := fun y => y * M.X (pS v) 3 y k) 4 (fun h => by rw [zx 3 1 (h3 1 (by omega))]) (fun h => by rw [zx 3 2 (h3 2 (by omega))]) (fun h => by rw [zx 3 3 (h3 3 (by omega))]) (fun h => by rw [zx 3 4 (h3 4 (by omega))]) ⟨by omega, by omega⟩
    exact ⟨sX1, sX2, sX3, sY, by unfold W_real; rw [sW1, sW2, sW3]; omega⟩

  have rS1 := pS_r 1 (by omega) (by omega)
  have rS2 := pS_r 2 (by omega) (by omega)
  have rS3 := pS_r 3 (by omega) (by omega)

  have sc_lin2 : ∀ (a x z : Nat), sc (a * x + 4 * z) = (a : Int) * sc x + 4 * sc z := by
    intro a x z; dsimp only [sc]; simp only [Int.natCast_add, Int.natCast_mul, Int.mul_add]
    have h4 : ((4 : Nat) : Int) = 4 := rfl; rw [h4]
    have c1 : (E : Int) * ((a : Int) * (x : Int)) = (a : Int) * ((E : Int) * (x : Int)) := by ac_rfl
    have c2 : (E : Int) * (4 * (z : Int)) = 4 * ((E : Int) * (z : Int)) := by ac_rfl
    omega

  have heffS1 : (44 + 124 * (2 ^ (N - 3) : Int)) * (1 * s1 + 4 * g1) ≥ (47 + 112 * (2 ^ (N - 3) : Int)) * 4 * D + μ := by
    have h := hlift_eff (pS 1) eS1 4 heS1p (le_listMax (by simp [es])) (pS_opt 1 (by omega)) (hES1 k (le_listMax (by simp [ks])))
    have hw : sc (W_real M (pS 1) k) = 1 * s1 + 4 * g1 := by rw [rS1.2.2.2.2, sc_lin2]; dsimp only [s1, g1]; omega
    rw [← hw]; exact h
  have heffS2 : (44 + 124 * (2 ^ (N - 3) : Int)) * (2 * s2 + 4 * g2) ≥ (47 + 112 * (2 ^ (N - 3) : Int)) * 4 * D + μ := by
    have h := hlift_eff (pS 2) eS2 4 heS2p (le_listMax (by simp [es])) (pS_opt 2 (by omega)) (hES2 k (le_listMax (by simp [ks])))
    have hw : sc (W_real M (pS 2) k) = 2 * s2 + 4 * g2 := by rw [rS2.2.2.2.2, sc_lin2]; dsimp only [s2, g2]; omega
    rw [← hw]; exact h
  have heffS3 : (44 + 124 * (2 ^ (N - 3) : Int)) * (3 * s3 + 4 * g3) ≥ (47 + 112 * (2 ^ (N - 3) : Int)) * 4 * D + μ := by
    have h := hlift_eff (pS 3) eS3 4 heS3p (le_listMax (by simp [es])) (pS_opt 3 (by omega)) (hES3 k (le_listMax (by simp [ks])))
    have hw : sc (W_real M (pS 3) k) = 3 * s3 + 4 * g3 := by rw [rS3.2.2.2.2, sc_lin2]; dsimp only [s3, g3]; omega
    rw [← hw]; exact h

  -- Instantiate feasibility, yA/yB, IR, DSIC, and chain inequalities at k
  have mk_simAB : ∀ (a b : Nat) (x1 x2 x3 y : Nat),
      E * (x1 + x2 + x3) ≤ E * (k + y) + k →
      (sc x1 - sc y) + (sc x2 - sc y) + sc y + sc x3 ≤ D + δ := by
    intro _ _ x1 x2 x3 y h
    have hi : ((E * (x1 + x2 + x3) : Nat) : Int) ≤ ((E * (k + y) + k : Nat) : Int) := by omega
    dsimp only [sc, D, δ]; simp only [Int.natCast_add, Int.natCast_mul, Int.mul_add] at hi; omega

  have hsimA1 : qA1 + qB1 + qAB1 + qG1 ≤ D + δ := by
    have h := hKfA1 k (le_listMax (by simp [ks])); dsimp only at h
    rw [rA1.1, rA1.2.1, rA1.2.2.1, rA1.2.2.2.1] at h; exact mk_simAB 1 4 _ _ _ _ h
  have hsimA2 : qA2 + qB2 + qAB2 + qG2 ≤ D + δ := by
    have h := hKfA2 k (le_listMax (by simp [ks])); dsimp only at h
    rw [rA2.1, rA2.2.1, rA2.2.2.1, rA2.2.2.2.1] at h; exact mk_simAB 2 4 _ _ _ _ h
  have hsimA3 : qA3 + qB3 + qAB3 + qG3 ≤ D + δ := by
    have h := hKfA3 k (le_listMax (by simp [ks])); dsimp only at h
    rw [rA3.1, rA3.2.1, rA3.2.2.1, rA3.2.2.2.1] at h; exact mk_simAB 3 4 _ _ _ _ h
  have hsimB1 : rA1v + rB1v + rAB1 + rG1 ≤ D + δ := by
    have h := hKfB1 k (le_listMax (by simp [ks])); dsimp only at h
    rw [rB1.1, rB1.2.1, rB1.2.2.1, rB1.2.2.2.1] at h; exact mk_simAB 4 1 _ _ _ _ h
  have hsimB2 : rA2v + rB2v + rAB2 + rG2 ≤ D + δ := by
    have h := hKfB2 k (le_listMax (by simp [ks])); dsimp only at h
    rw [rB2.1, rB2.2.1, rB2.2.2.1, rB2.2.2.2.1] at h; exact mk_simAB 4 2 _ _ _ _ h
  have hsimB3 : rA3v + rB3v + rAB3 + rG3 ≤ D + δ := by
    have h := hKfB3 k (le_listMax (by simp [ks])); dsimp only at h
    rw [rB3.1, rB3.2.1, rB3.2.2.1, rB3.2.2.2.1] at h; exact mk_simAB 4 3 _ _ _ _ h
  have hsim4 : qA4 + qB4 + qAB4 + qG4 ≤ D + δ := by
    have h := hKf4 k (le_listMax (by simp [ks])); dsimp only at h
    rw [r44.1, r44.2.1, r44.2.2.1, r44.2.2.2.1] at h; exact mk_simAB 4 4 _ _ _ _ h

  have hsimS1 : s1 + g1 ≤ D + δ := by
    have h := hKfS1 k (le_listMax (by simp [ks])); dsimp only at h
    rw [rS1.1, rS1.2.1, rS1.2.2.1, rS1.2.2.2.1] at h
    simp only [Nat.add_zero] at h
    have hi : ((E * (M.X (pS 1) 1 1 k + M.X (pS 1) 3 4 k) : Nat) : Int) ≤ ((E * k + k : Nat) : Int) := by omega
    dsimp only [s1, g1, sc, D, δ]; simp only [Int.natCast_add, Int.natCast_mul, Int.mul_add] at hi; omega
  have hsimS2 : s2 + g2 ≤ D + δ := by
    have h := hKfS2 k (le_listMax (by simp [ks])); dsimp only at h
    rw [rS2.1, rS2.2.1, rS2.2.2.1, rS2.2.2.2.1] at h
    simp only [Nat.add_zero] at h
    have hi : ((E * (M.X (pS 2) 1 2 k + M.X (pS 2) 3 4 k) : Nat) : Int) ≤ ((E * k + k : Nat) : Int) := by omega
    dsimp only [s2, g2, sc, D, δ]; simp only [Int.natCast_add, Int.natCast_mul, Int.mul_add] at hi; omega
  have hsimS3 : s3 + g3 ≤ D + δ := by
    have h := hKfS3 k (le_listMax (by simp [ks])); dsimp only at h
    rw [rS3.1, rS3.2.1, rS3.2.2.1, rS3.2.2.2.1] at h
    simp only [Nat.add_zero] at h
    have hi : ((E * (M.X (pS 3) 1 3 k + M.X (pS 3) 3 4 k) : Nat) : Int) ≤ ((E * k + k : Nat) : Int) := by omega
    dsimp only [s3, g3, sc, D, δ]; simp only [Int.natCast_add, Int.natCast_mul, Int.mul_add] at hi; omega
  have hsim_ch2 : qG_ch2 ≤ D + δ := by
    have h := hKfc k (le_listMax (by simp [ks])); dsimp only at h
    have hzc : ∀ m v, pCh 0 m v = 0 → M.X (pCh 0) m v k = 0 := fun m v hz => (hM.supp _ m v hz k).1
    have hzyc : ∀ a b, M.Y (pCh 0) a b k = 0 := fun a b => hM.ysupp _ a b (Or.inl (by unfold pCh ind; simp)) k
    have sX1 := sumVN_zero (f := fun v => M.X (pCh 0) 1 v k) (hzc 1 1 (by decide)) (hzc 1 2 (by decide)) (hzc 1 3 (by decide)) (hzc 1 4 (by decide))
    have sX2 := sumVN_zero (f := fun v => M.X (pCh 0) 2 v k) (hzc 2 1 (by decide)) (hzc 2 2 (by decide)) (hzc 2 3 (by decide)) (hzc 2 4 (by decide))
    have sX3 := sumVN_eq_of_zero (f := fun v => M.X (pCh 0) 3 v k) 4 (fun _ => hzc 3 1 (by decide)) (fun _ => hzc 3 2 (by decide)) (fun _ => hzc 3 3 (by decide)) (fun h => absurd rfl h) ⟨by omega, by omega⟩
    have sY : sumVN (fun a => sumVN (fun b => M.Y (pCh 0) a b k)) = 0 :=
      sumVN_zero (sumVN_zero (hzyc 1 1) (hzyc 1 2) (hzyc 1 3) (hzyc 1 4))
                 (sumVN_zero (hzyc 2 1) (hzyc 2 2) (hzyc 2 3) (hzyc 2 4))
                 (sumVN_zero (hzyc 3 1) (hzyc 3 2) (hzyc 3 3) (hzyc 3 4))
                 (sumVN_zero (hzyc 4 1) (hzyc 4 2) (hzyc 4 3) (hzyc 4 4))
    rw [sX1, sX2, sX3, sY] at h
    simp only [Nat.add_zero, Nat.zero_add] at h
    have hi : ((E * M.X (pCh 0) 3 4 k : Nat) : Int) ≤ ((E * k + k : Nat) : Int) := by omega
    dsimp only [qG_ch2, sc, D, δ]; simp only [Int.natCast_add, Int.natCast_mul] at hi; omega

  have mk_nn : ∀ (y x : Nat), E * y ≤ E * x + k → (sc x - sc y) + δ ≥ 0 := by
    intro y x h
    have hi : ((E * y : Nat) : Int) ≤ ((E * x + k : Nat) : Int) := by omega
    dsimp only [sc, δ]; simp only [Int.natCast_add, Int.natCast_mul] at hi; omega

  have hqA1 : qA1 + δ ≥ 0 := by have h := hKyA1 k (le_listMax (by simp [ks])); dsimp only at h; rw [rA1.2.2.2.2.1] at h; exact mk_nn _ _ h
  have hqA2 : qA2 + δ ≥ 0 := by have h := hKyA2 k (le_listMax (by simp [ks])); dsimp only at h; rw [rA2.2.2.2.2.1] at h; exact mk_nn _ _ h
  have hqA3 : qA3 + δ ≥ 0 := by have h := hKyA3 k (le_listMax (by simp [ks])); dsimp only at h; rw [rA3.2.2.2.2.1] at h; exact mk_nn _ _ h
  have hrB1 : rB1v + δ ≥ 0 := by have h := hKyB1 k (le_listMax (by simp [ks])); dsimp only at h; rw [rB1.2.2.2.2.2.1] at h; exact mk_nn _ _ h
  have hrB2 : rB2v + δ ≥ 0 := by have h := hKyB2 k (le_listMax (by simp [ks])); dsimp only at h; rw [rB2.2.2.2.2.2.1] at h; exact mk_nn _ _ h
  have hrB3 : rB3v + δ ≥ 0 := by have h := hKyB3 k (le_listMax (by simp [ks])); dsimp only at h; rw [rB3.2.2.2.2.2.1] at h; exact mk_nn _ _ h

  have hirA1 : pA1 ≤ 1 * (qA1 + qAB1) + δ := by
    have h := hKirA1 k (le_listMax (by simp [ks])); dsimp only at h; rw [Nat.one_mul] at h
    have hi : ((E * M.Pay (pAB 1 4 kk) 1 1 k : Nat) : Int) ≤ ((E * M.X (pAB 1 4 kk) 1 1 k + k : Nat) : Int) := by omega
    dsimp only [pA1, qA1, qAB1, sc, δ]; simp only [Int.natCast_add, Int.natCast_mul] at hi; omega
  have hirB1 : pB1 ≤ 1 * (rB1v + rAB1) + δ := by
    have h := hKirB1 k (le_listMax (by simp [ks])); dsimp only at h; rw [Nat.one_mul] at h
    have hi : ((E * M.Pay (pAB 4 1 kk) 2 1 k : Nat) : Int) ≤ ((E * M.X (pAB 4 1 kk) 2 1 k + k : Nat) : Int) := by omega
    dsimp only [pB1, rB1v, rAB1, sc, δ]; simp only [Int.natCast_add, Int.natCast_mul] at hi; omega

  -- Helper for 1-to-1 DSIC inequalities
  have mk_dsic1 : ∀ (v x1 p1 x2 p2 : Nat),
      E * (v * x1 + p2) ≤ E * (v * x2 + p1) + k →
      (v : Int) * sc x2 - sc p2 + δ ≥ (v : Int) * sc x1 - sc p1 := by
    intro v x1 p1 x2 p2 h
    have hi : ((E * (v * x1 + p2) : Nat) : Int) ≤ ((E * (v * x2 + p1) + k : Nat) : Int) := by omega
    dsimp only [sc, δ]; simp only [Int.natCast_add, Int.natCast_mul, Int.mul_add] at hi
    have e1 : (E : Int) * ((v : Int) * (x1 : Int)) = (v : Int) * ((E : Int) * (x1 : Int)) := by ac_rfl
    have e2 : (E : Int) * ((v : Int) * (x2 : Int)) = (v : Int) * ((E : Int) * (x2 : Int)) := by ac_rfl
    omega

  have hdsic_A21 : 2 * (qA2 + qAB2) - pA2 + δ ≥ 2 * (qA1 + qAB1) - pA1 := by
    have h := hKdA21 k (le_listMax (by simp [ks])); dsimp only at h
    have c1 : pAB 2 4 kk 1 2 = 1 := by unfold pAB ind; simp
    have c2 : pAB 1 4 kk 1 1 = 1 := by unfold pAB ind; simp
    have hcv : covvN 1 1 2 = 2 := by decide
    rw [c1, c2, hcv] at h; simp only [Nat.one_mul] at h
    have h' := mk_dsic1 2 _ _ _ _ h
    dsimp only [qA2, qAB2, pA2, qA1, qAB1, pA1]; omega
  have hdsic_A32 : 3 * (qA3 + qAB3) - pA3 + δ ≥ 3 * (qA2 + qAB2) - pA2 := by
    have h := hKdA32 k (le_listMax (by simp [ks])); dsimp only at h
    have c1 : pAB 3 4 kk 1 3 = 1 := by unfold pAB ind; simp
    have c2 : pAB 2 4 kk 1 2 = 1 := by unfold pAB ind; simp
    have hcv : covvN 1 1 3 = 3 := by decide
    rw [c1, c2, hcv] at h; simp only [Nat.one_mul] at h
    have h' := mk_dsic1 3 _ _ _ _ h
    dsimp only [qA3, qAB3, pA3, qA2, qAB2, pA2]; omega
  have hdsic_A43 : 4 * (qA4 + qAB4) - pA4 + δ ≥ 4 * (qA3 + qAB3) - pA3 := by
    have h := hKdA43 k (le_listMax (by simp [ks])); dsimp only at h
    have c1 : pAB 4 4 kk 1 4 = 1 := by unfold pAB ind; simp
    have c2 : pAB 3 4 kk 1 3 = 1 := by unfold pAB ind; simp
    have hcv : covvN 1 1 4 = 4 := by decide
    rw [c1, c2, hcv] at h; simp only [Nat.one_mul] at h
    have h' := mk_dsic1 4 _ _ _ _ h
    dsimp only [qA4, qAB4, pA4, qA3, qAB3, pA3]; omega
  have hdsic_B21 : 2 * (rB2v + rAB2) - pB2 + δ ≥ 2 * (rB1v + rAB1) - pB1 := by
    have h := hKdB21 k (le_listMax (by simp [ks])); dsimp only at h
    have c1 : pAB 4 2 kk 2 2 = 1 := by unfold pAB ind; simp
    have c2 : pAB 4 1 kk 2 1 = 1 := by unfold pAB ind; simp
    have hcv : covvN 2 2 2 = 2 := by decide
    rw [c1, c2, hcv] at h; simp only [Nat.one_mul] at h
    have h' := mk_dsic1 2 _ _ _ _ h
    dsimp only [rB2v, rAB2, pB2, rB1v, rAB1, pB1]; omega
  have hdsic_B32 : 3 * (rB3v + rAB3) - pB3 + δ ≥ 3 * (rB2v + rAB2) - pB2 := by
    have h := hKdB32 k (le_listMax (by simp [ks])); dsimp only at h
    have c1 : pAB 4 3 kk 2 3 = 1 := by unfold pAB ind; simp
    have c2 : pAB 4 2 kk 2 2 = 1 := by unfold pAB ind; simp
    have hcv : covvN 2 2 3 = 3 := by decide
    rw [c1, c2, hcv] at h; simp only [Nat.one_mul] at h
    have h' := mk_dsic1 3 _ _ _ _ h
    dsimp only [rB3v, rAB3, pB3, rB2v, rAB2, pB2]; omega
  have hdsic_B43 : 4 * (qB4 + qAB4) - pB4 + δ ≥ 4 * (rB3v + rAB3) - pB3 := by
    have h := hKdB43 k (le_listMax (by simp [ks])); dsimp only at h
    have c1 : pAB 4 4 kk 2 4 = 1 := by unfold pAB ind; simp
    have c2 : pAB 4 3 kk 2 3 = 1 := by unfold pAB ind; simp
    have hcv : covvN 2 2 4 = 4 := by decide
    rw [c1, c2, hcv] at h; simp only [Nat.one_mul] at h
    have h' := mk_dsic1 4 _ _ _ _ h
    dsimp only [qB4, qAB4, pB4, rB3v, rAB3, pB3]; omega
  have hdsic_S12 : 1 * s1 - ps1 + δ ≥ 1 * s2 - ps2 := by
    have h := hKdS12 k (le_listMax (by simp [ks])); dsimp only at h
    have c1 : pS 1 1 1 = 1 := by decide
    have c2 : pS 2 1 2 = 1 := by decide
    have hcv : covvN 1 1 1 = 1 := by decide
    rw [c1, c2, hcv] at h; simp only [Nat.one_mul] at h
    have hi : ((E * (M.X (pS 2) 1 2 k + M.Pay (pS 1) 1 1 k) : Nat) : Int) ≤
              ((E * (M.X (pS 1) 1 1 k + M.Pay (pS 2) 1 2 k) + k : Nat) : Int) := by omega
    dsimp only [s1, ps1, s2, ps2, sc, δ]; simp only [Int.natCast_add, Int.natCast_mul, Int.mul_add] at hi; omega
  have hdsic_S23 : 2 * s2 - ps2 + δ ≥ 2 * s3 - ps3 := by
    have h := hKdS23 k (le_listMax (by simp [ks])); dsimp only at h
    have c1 : pS 2 1 2 = 1 := by decide
    have c2 : pS 3 1 3 = 1 := by decide
    have hcv : covvN 1 1 2 = 2 := by decide
    rw [c1, c2, hcv] at h; simp only [Nat.one_mul] at h
    have h' := mk_dsic1 2 _ _ _ _ h
    dsimp only [s2, ps2, s3, ps3]; omega
  have hdsic_S3c : 2 * (3 * s3 - ps3) + δ ≥ 3 * qG_ch2 - PG2 := by
    have h := hKdS3c k (le_listMax (by simp [ks])); dsimp only at h
    have c1 : pS 3 1 3 = 1 := by decide
    have c2 : pCh 0 3 4 = 2 := by decide
    have hcv : covvN 3 1 3 = 3 := by decide
    rw [c1, c2, hcv] at h; simp only [Nat.one_mul] at h
    have hi : ((E * (3 * M.X (pCh 0) 3 4 k + 2 * M.Pay (pS 3) 1 3 k) : Nat) : Int) ≤
              ((E * (2 * (3 * M.X (pS 3) 1 3 k) + M.Pay (pCh 0) 3 4 k) + k : Nat) : Int) := by omega
    dsimp only [s3, ps3, qG_ch2, PG2, sc, δ]; simp only [Int.natCast_add, Int.natCast_mul, Int.mul_add] at hi
    have h2 : ((2 : Nat) : Int) = 2 := rfl; have h3 : ((3 : Nat) : Int) = 3 := rfl; rw [h2, h3] at hi
    have e1 : (E : Int) * (3 * (M.X (pCh 0) 3 4 k : Int)) = 3 * ((E : Int) * (M.X (pCh 0) 3 4 k : Int)) := by ac_rfl
    have e2 : (E : Int) * (2 * (M.Pay (pS 3) 1 3 k : Int)) = 2 * ((E : Int) * (M.Pay (pS 3) 1 3 k : Int)) := by ac_rfl
    have e3 : (E : Int) * (2 * (3 * (M.X (pS 3) 1 3 k : Int))) = 6 * ((E : Int) * (M.X (pS 3) 1 3 k : Int)) := by
      have h6 : (6 : Int) = 2 * 3 := rfl; rw [h6]; ac_rfl
    omega

  -- Chain telescoping via chain_agg_slack
  let s : Nat → Int := fun j => 4 * sc (M.X (pCh j) 3 4 k) - sc (M.Pay (pCh j) 3 4 k)
  have hch_step : ∀ j, j < N - 3 → ((j : Int) + 3) * s j + δ ≥ 2 * ((j : Int) + 2) * s (j + 1) := by
    intro j hj
    have h := hKch j hj k (le_listMax (by simp [ks]))
    have hi : ((E * ((j + 2) * (2 * 4 * M.X (pCh (j + 1)) 3 4 k) + (j + 3) * M.Pay (pCh j) 3 4 k) : Nat) : Int) ≤
              ((E * ((j + 3) * (4 * M.X (pCh j) 3 4 k) + (j + 2) * (2 * M.Pay (pCh (j + 1)) 3 4 k)) + k : Nat) : Int) := by omega
    dsimp only [s, sc, δ]
    simp only [Int.natCast_add, Int.natCast_mul, Int.mul_add] at hi
    rw [Int.mul_sub, Int.mul_sub]
    have h2 : ((2 : Nat) : Int) = 2 := rfl; have h3 : ((3 : Nat) : Int) = 3 := rfl; have h4 : ((4 : Nat) : Int) = 4 := rfl; rw [h2, h3, h4] at hi
    have a1 : (E : Int) * (((j : Int) + 2) * (2 * 4 * (M.X (pCh (j + 1)) 3 4 k : Int))) =
              2 * ((j : Int) + 2) * (4 * ((E : Int) * (M.X (pCh (j + 1)) 3 4 k : Int))) := by ac_rfl
    have a2 : (E : Int) * (((j : Int) + 3) * (M.Pay (pCh j) 3 4 k : Int)) =
              ((j : Int) + 3) * ((E : Int) * (M.Pay (pCh j) 3 4 k : Int)) := by ac_rfl
    have a3 : (E : Int) * (((j : Int) + 3) * (4 * (M.X (pCh j) 3 4 k : Int))) =
              ((j : Int) + 3) * (4 * ((E : Int) * (M.X (pCh j) 3 4 k : Int))) := by ac_rfl
    have a4 : (E : Int) * (((j : Int) + 2) * (2 * (M.Pay (pCh (j + 1)) 3 4 k : Int))) =
              2 * ((j : Int) + 2) * ((E : Int) * (M.Pay (pCh (j + 1)) 3 4 k : Int)) := by ac_rfl
    omega
  have hagg := chain_agg_slack s δ (by dsimp only [δ]; omega) (N - 3) hch_step
  have hend_step : s (N - 3) + δ ≥ ((N - 3 : Nat) + 2 : Int) * (4 * qAB4 - pA4 - pB4) := by
    have h := hKend k (le_listMax (by simp [ks])); dsimp only at h
    have hcv1 : covvN 1 3 4 = 0 := by decide
    have hcv2 : covvN 2 3 4 = 0 := by decide
    rw [hpCh_end, hpAB_A, hpAB_B, hcv1, hcv2] at h
    simp only [↓reduceIte, Nat.one_mul, Nat.zero_mul, Nat.mul_zero, Nat.zero_add, and_self] at h
    have hi : ((E * ((N - 1) * (4 * M.Y (pAB 4 4 kk) 4 4 k) + M.Pay (pCh (N - 3)) 3 4 k) : Nat) : Int) ≤
              ((E * (4 * M.X (pCh (N - 3)) 3 4 k + (N - 1) * (M.Pay (pAB 4 4 kk) 1 4 k + M.Pay (pAB 4 4 kk) 2 4 k)) + k : Nat) : Int) := by omega
    have hN1 : ((N - 1 : Nat) : Int) = ((N - 3 : Nat) : Int) + 2 := by omega
    dsimp only [s, qAB4, pA4, pB4, sc, δ]
    simp only [Int.natCast_add, Int.natCast_mul, Int.mul_add, Int.mul_sub] at hi ⊢
    have h4 : ((4 : Nat) : Int) = 4 := rfl; rw [h4, hN1] at hi
    have e1 : (E : Int) * ((((N - 3 : Nat) : Int) + 2) * (4 * (M.Y (pAB 4 4 kk) 4 4 k : Int))) =
              (((N - 3 : Nat) : Int) + 2) * (4 * ((E : Int) * (M.Y (pAB 4 4 kk) 4 4 k : Int))) := by ac_rfl
    have e2 : (E : Int) * (4 * (M.X (pCh (N - 3)) 3 4 k : Int)) = 4 * ((E : Int) * (M.X (pCh (N - 3)) 3 4 k : Int)) := by ac_rfl
    have e3 : (E : Int) * ((((N - 3 : Nat) : Int) + 2) * (M.Pay (pAB 4 4 kk) 1 4 k : Int)) =
              (((N - 3 : Nat) : Int) + 2) * ((E : Int) * (M.Pay (pAB 4 4 kk) 1 4 k : Int)) := by ac_rfl
    have e4 : (E : Int) * ((((N - 3 : Nat) : Int) + 2) * (M.Pay (pAB 4 4 kk) 2 4 k : Int)) =
              (((N - 3 : Nat) : Int) + 2) * ((E : Int) * (M.Pay (pAB 4 4 kk) 2 4 k : Int)) := by ac_rfl
    omega
  have hch_bound : 4 * qG_ch2 - PG2 + 4 * (2 ^ (N - 3) : Int) * δ ≥
      2 * (2 ^ (N - 3) : Int) * (4 * qAB4 - pA4 - pB4) := by
    have hp := pow2_pos (N - 3 + 1)
    have hm1 := Int.mul_le_mul_of_nonneg_left hend_step (Int.le_of_lt hp)
    have hpow : (2 ^ (N - 3 + 1) : Int) = 2 * (2 ^ (N - 3) : Int) := by rw [Int.pow_succ, Int.mul_comm]
    have hδ_nn : (0 : Int) ≤ δ := by dsimp only [δ]; omega
    have hδ_le : (2 ^ (N - 3 + 1) : Int) * δ ≤ (((N - 3 : Nat) : Int) + 2) * (2 ^ (N - 3 + 1) : Int) * δ := by
      have hm := Int.mul_le_mul_of_nonneg_right (show (1 : Int) ≤ ((N - 3 : Nat) : Int) + 2 by omega)
        (Int.mul_nonneg (Int.le_of_lt hp) hδ_nn)
      simp only [Int.one_mul, ← Int.mul_assoc] at hm; exact hm
    have hcomb : (((N - 3 : Nat) : Int) + 2) * (2 * (2 ^ (N - 3) : Int) * (4 * qAB4 - pA4 - pB4)) ≤
        (((N - 3 : Nat) : Int) + 2) * (s 0 + 4 * (2 ^ (N - 3) : Int) * δ) := by
      rw [Int.mul_add] at hm1 ⊢
      have eR : (2 ^ (N - 3 + 1) : Int) * ((((N - 3 : Nat) : Int) + 2) * (4 * qAB4 - pA4 - pB4)) =
                (((N - 3 : Nat) : Int) + 2) * (2 * (2 ^ (N - 3) : Int) * (4 * qAB4 - pA4 - pB4)) := by rw [hpow]; ac_rfl
      have eL : (((N - 3 : Nat) : Int) + 2) * (2 ^ (N - 3 + 1) : Int) * δ +
                (((N - 3 : Nat) : Int) + 2) * (2 ^ (N - 3 + 1) : Int) * δ =
                (((N - 3 : Nat) : Int) + 2) * (4 * (2 ^ (N - 3) : Int) * δ) := by
        rw [hpow, Int.mul_assoc (((N - 3 : Nat) : Int) + 2), ← Int.mul_add]
        congr 1
        have h22 : ∀ x : Int, 2 * x + 2 * x = 4 * x := fun x => by omega
        rw [Int.mul_assoc 2, Int.mul_assoc 4]; exact h22 ((2 ^ (N - 3) : Int) * δ)
      omega
    exact Int.le_of_mul_le_mul_left hcomb (by omega : (0 : Int) < ((N - 3 : Nat) : Int) + 2)
  have hdom : (44 + 124 * (2 ^ (N - 3) : Int)) * ((62 + 260 * (2 ^ (N - 3) : Int)) * δ) <
      (11 + 22 * (2 ^ (N - 3) : Int)) * μ := by
    have ht1 : (2 ^ (N - 3) : Int) ≥ 1 := pow2_pos (N - 3)
    dsimp only [μ, δ]
    have hposA : (44 + 124 * (2 ^ (N - 3) : Int)) * (62 + 260 * (2 ^ (N - 3) : Int)) * (k : Int) ≥ 0 := by
      have h1 : (44 + 124 * (2 ^ (N - 3) : Int)) ≥ 0 := by omega
      have h2 : (62 + 260 * (2 ^ (N - 3) : Int)) ≥ 0 := by omega
      exact Int.mul_nonneg (Int.mul_nonneg h1 h2) (by omega)
    have h11 : (1 : Int) ≤ 11 + 22 * (2 ^ (N - 3) : Int) := by omega
    have hmul := Int.mul_le_mul_of_nonneg_right h11 hposA
    simp only [Int.one_mul] at hmul
    rw [Int.mul_add, Int.mul_one, ← Int.mul_assoc]
    omega
  exact farkas_core_V4_slack N D δ μ (by dsimp only [δ]; omega)
    qA1 qB1 qAB1 qG1 pA1 hqA1 hsimA1 heffA1 hirA1
    qA2 qB2 qAB2 qG2 pA2 hqA2 hsimA2 heffA2
    qA3 qB3 qAB3 qG3 pA3 hqA3 hsimA3 heffA3
    rA1v rB1v rAB1 rG1 pB1 hrB1 hsimB1 heffB1 hirB1
    rA2v rB2v rAB2 rG2 pB2 hrB2 hsimB2 heffB2
    rA3v rB3v rAB3 rG3 pB3 hrB3 hsimB3 heffB3
    qA4 qB4 qAB4 qG4 pA4 pB4 (by dsimp only [qG4, sc]; exact Int.mul_nonneg (by omega) (by omega)) hsim4
    s1 g1 ps1 s2 g2 ps2 s3 g3 ps3 (by dsimp only [ps1, sc]; exact Int.mul_nonneg (by omega) (by omega))
    hsimS1 heffS1 hsimS2 heffS2 hsimS3 heffS3
    qG_ch2 PG2 hsim_ch2 hch_bound
    hdsic_A21 hdsic_A32 hdsic_A43 hdsic_B21 hdsic_B32 hdsic_B43
    hdsic_S12 hdsic_S23 hdsic_S3c hdom

end Pinch28_31_Real

#check @Pinch28_31_Real.boundedRegR_W_of_coords
#check @Pinch28_31_Real.leR_embedQ_iff
#check @Pinch28_31_Real.half_v4_witness_boundedRegR
#check @Pinch28_31_Real.realAxioms_nonvacuous
#check @Pinch28_31_Real.farkas_ub_V4_real_R
#print axioms Pinch28_31_Real.boundedRegR_W_of_coords
#print axioms Pinch28_31_Real.leR_embedQ_iff
#print axioms Pinch28_31_Real.half_v4_witness_boundedRegR
#print axioms Pinch28_31_Real.realAxioms_nonvacuous
#print axioms Pinch28_31_Real.farkas_ub_V4_real_R
