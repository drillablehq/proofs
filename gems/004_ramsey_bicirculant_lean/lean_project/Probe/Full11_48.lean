import Probe.BridgeCore
import Probe.Core11_48_Refute
import Probe.Core11_48_Part0
import Probe.Core11_48_Part1
import Probe.Core11_48_Part2
import Probe.Core11_48_Part3
import Probe.Core11_48_Part4
import Probe.Core11_48_Part5
import Probe.Core11_48_Part6
import Probe.Core11_48_Part7
import Probe.Core11_48_Part8
import Probe.Core11_48_Part9
import Probe.Core11_48_Part10
import Probe.Core11_48_Part11
import Probe.Core11_48_Part12
import Probe.Core11_48_Part13
import Probe.Core11_48_Part14
import Probe.Core11_48_Part15

set_option maxHeartbeats 0
set_option maxRecDepth 20000

open BicirculantBridge

namespace Full11_48

def q0 : List Sat.Clause :=
  (Core11_48_Part0.part ++ Core11_48_Part1.part) ++ (Core11_48_Part2.part ++ Core11_48_Part3.part)
def q1 : List Sat.Clause :=
  (Core11_48_Part4.part ++ Core11_48_Part5.part) ++ (Core11_48_Part6.part ++ Core11_48_Part7.part)
def q2 : List Sat.Clause :=
  (Core11_48_Part8.part ++ Core11_48_Part9.part) ++ (Core11_48_Part10.part ++ Core11_48_Part11.part)
def q3 : List Sat.Clause :=
  (Core11_48_Part12.part ++ Core11_48_Part13.part) ++ (Core11_48_Part14.part ++ Core11_48_Part15.part)

def all_parts_11_48 : List Sat.Clause := (q0 ++ q1) ++ (q2 ++ q3)

theorem sat_all_parts_11_48 (G' : SimpleGraph (Fin 48))
    (hinv : IsAut G' (canonShiftEquiv 24))
    (hcf : G'.CliqueFree 3) (hind : NoIndSet G' 11) :
    Sat.Valuation.satisfies_fmla (valOfGraph 24 G') all_parts_11_48 :=
  L2_fmla_append
    (L2_fmla_append
      (L2_fmla_append
        (L2_fmla_append (Core11_48_Part0.sat_part G' hinv hcf hind) (Core11_48_Part1.sat_part G' hinv hcf hind))
        (L2_fmla_append (Core11_48_Part2.sat_part G' hinv hcf hind) (Core11_48_Part3.sat_part G' hinv hcf hind)))
      (L2_fmla_append
        (L2_fmla_append (Core11_48_Part4.sat_part G' hinv hcf hind) (Core11_48_Part5.sat_part G' hinv hcf hind))
        (L2_fmla_append (Core11_48_Part6.sat_part G' hinv hcf hind) (Core11_48_Part7.sat_part G' hinv hcf hind))))
    (L2_fmla_append
      (L2_fmla_append
        (L2_fmla_append (Core11_48_Part8.sat_part G' hinv hcf hind) (Core11_48_Part9.sat_part G' hinv hcf hind))
        (L2_fmla_append (Core11_48_Part10.sat_part G' hinv hcf hind) (Core11_48_Part11.sat_part G' hinv hcf hind)))
      (L2_fmla_append
        (L2_fmla_append (Core11_48_Part12.sat_part G' hinv hcf hind) (Core11_48_Part13.sat_part G' hinv hcf hind))
        (L2_fmla_append (Core11_48_Part14.sat_part G' hinv hcf hind) (Core11_48_Part15.sat_part G' hinv hcf hind))))

theorem ctx_eq_all_parts : core_11_48_ctx = all_parts_11_48 := rfl

/-- **Second Open-Order Ramsey Nonexistence Theorem (`R(3,11) ∈ [47, 50]`, `n = 48`)**:
    No 48-vertex graph admitting an automorphism of cycle type `[24, 24]` (bicirculant)
    is triangle-free with independence number `< 11`.
    Proved end-to-end in Lean 4 with zero `sorry`, zero `Lean.ofReduceBool`, and only
    standard axioms `[propext, Classical.choice, Quot.sound]`. -/
theorem no_bicirculant_ramsey_3_11_48 :
    ∀ G : SimpleGraph (Fin 48),
      (∃ σ : Equiv.Perm (Fin 48), IsAut G σ ∧ HasTwoCycles 24 σ) →
      ¬ (G.CliqueFree 3 ∧ G.indepNum < 11) := by
  intro G ⟨σ, haut, hcyc⟩
  refine bicirculant_ramsey_unsat_direct (m := 24) (k := 11)
    core_11_48_ctx core_11_48_prf ?_ G σ haut hcyc
  intro G' hinv hcf hind
  rw [ctx_eq_all_parts]
  exact sat_all_parts_11_48 G' hinv hcf hind

end Full11_48

#print axioms Full11_48.no_bicirculant_ramsey_3_11_48
