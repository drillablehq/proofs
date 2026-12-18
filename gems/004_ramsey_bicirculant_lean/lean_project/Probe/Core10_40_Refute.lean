import Mathlib.Tactic.Sat.FromLRAT

set_option maxHeartbeats 0

open Lean Elab Term in
elab "lrat_refute " ctxId:ident prfId:ident cnf:term:max lrat:term:max : command => do
  let ns ← getCurrNamespace
  Command.liftTermElabM do
    let cnf ← unsafe evalTerm String (mkConst ``String) cnf
    let lrat ← unsafe evalTerm String (mkConst ``String) lrat
    let (_, ctx, _, proof) ← Mathlib.Tactic.Sat.fromLRATAux cnf lrat (ns ++ ctxId.getId)
    addDecl <| Declaration.defnDecl {
      name := ns ++ ctxId.getId
      levelParams := []
      type := mkConst ``Sat.Fmla
      value := ctx
      hints := ReducibilityHints.abbrev
      safety := DefinitionSafety.safe
    }
    addDecl <| Declaration.thmDecl {
      name := ns ++ prfId.getId
      levelParams := []
      type := mkApp2 (mkConst ``Sat.Fmla.proof) (mkConst (ns ++ ctxId.getId)) (mkConst ``Sat.Clause.nil)
      value := proof
    }

lrat_refute core_10_40_ctx core_10_40_prf
  (include_str "core10_40.cnf")
  (include_str "core10_40.lrat")

#print axioms core_10_40_prf
