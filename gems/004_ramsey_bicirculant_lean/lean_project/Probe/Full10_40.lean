import Probe.BridgeCore
import Probe.Core10_40_Refute
import Probe.Core10_40_Part0
import Probe.Core10_40_Part1
import Probe.Core10_40_Part2
import Probe.Core10_40_Part3
import Probe.Core10_40_Part4
import Probe.Core10_40_Part5
import Probe.Core10_40_Part6
import Probe.Core10_40_Part7

set_option maxHeartbeats 0
set_option maxRecDepth 20000

open BicirculantBridge

namespace Full10_40

def all_parts_10_40 : List Sat.Clause :=
  ((Core10_40_Part0.part ++ Core10_40_Part1.part) ++ (Core10_40_Part2.part ++ Core10_40_Part3.part)) ++
  ((Core10_40_Part4.part ++ Core10_40_Part5.part) ++ (Core10_40_Part6.part ++ Core10_40_Part7.part))

theorem sat_all_parts_10_40 (G' : SimpleGraph (Fin 40))
    (hinv : IsAut G' (canonShiftEquiv 20))
    (hcf : G'.CliqueFree 3) (hind : NoIndSet G' 10) :
    Sat.Valuation.satisfies_fmla (valOfGraph 20 G') all_parts_10_40 :=
  L2_fmla_append
    (L2_fmla_append
      (L2_fmla_append (Core10_40_Part0.sat_part G' hinv hcf hind) (Core10_40_Part1.sat_part G' hinv hcf hind))
      (L2_fmla_append (Core10_40_Part2.sat_part G' hinv hcf hind) (Core10_40_Part3.sat_part G' hinv hcf hind)))
    (L2_fmla_append
      (L2_fmla_append (Core10_40_Part4.sat_part G' hinv hcf hind) (Core10_40_Part5.sat_part G' hinv hcf hind))
      (L2_fmla_append (Core10_40_Part6.sat_part G' hinv hcf hind) (Core10_40_Part7.sat_part G' hinv hcf hind)))

theorem ctx_eq_all_parts : core_10_40_ctx = all_parts_10_40 := rfl

/-- **Main Open-Order Ramsey Nonexistence Theorem (`R(3,10) ∈ [40, 42]`, `n = 40`)**:
    No 40-vertex graph admitting an automorphism of cycle type `[20, 20]` (bicirculant)
    is triangle-free with independence number `< 10`.
    Proved end-to-end in Lean 4 with zero `sorry`, zero `Lean.ofReduceBool`, and only
    standard axioms `[propext, Classical.choice, Quot.sound]`. -/
theorem no_bicirculant_ramsey_3_10_40 :
    ∀ G : SimpleGraph (Fin 40),
      (∃ σ : Equiv.Perm (Fin 40), IsAut G σ ∧ HasTwoCycles 20 σ) →
      ¬ (G.CliqueFree 3 ∧ G.indepNum < 10) := by
  intro G ⟨σ, haut, hcyc⟩
  refine bicirculant_ramsey_unsat_direct (m := 20) (k := 10)
    core_10_40_ctx core_10_40_prf ?_ G σ haut hcyc
  intro G' hinv hcf hind
  rw [ctx_eq_all_parts]
  exact sat_all_parts_10_40 G' hinv hcf hind

end Full10_40

#print axioms Full10_40.no_bicirculant_ramsey_3_10_40
