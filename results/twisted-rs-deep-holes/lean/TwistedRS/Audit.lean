import TwistedRS.Main

/-!
# Axiom audit

`#assert_standard_axioms foo` walks the transitive dependencies of `foo` with
`Lean.collectAxioms` and fails the build if any axiom other than `propext`, `Classical.choice`
and `Quot.sound` appears, in particular `sorryAx`. So `lake build` succeeding certifies that the
theorems below use only Lean's three standard axioms. The headline is
`TRSConj2.General.conjecture2_false_k2` in `TwistedRS/General.lean`.
-/

section AxiomAudit

open Lean Elab Command in
/-- Fails unless `id` depends only on `propext`, `Classical.choice` and `Quot.sound`. -/
elab "#assert_standard_axioms " id:ident : command => do
  let n ← liftCoreM <| realizeGlobalConstNoOverload id
  let axs ← liftCoreM <| collectAxioms n
  for a in axs do
    unless a == ``propext || a == ``Classical.choice || a == ``Quot.sound do
      throwError "{n} depends on {a}, which is not one of propext, Classical.choice, Quot.sound"
  logInfo m!"{n} depends on: {axs.toList}"

end AxiomAudit

#assert_standard_axioms TRSConj2.General.conjecture2_false_k2
#assert_standard_axioms TRSConj2.General.w_deepHole
#assert_standard_axioms TRSConj2.General.w_not_standard
#assert_standard_axioms conjecture2_false'
#assert_standard_axioms conjecture2_false
#assert_standard_axioms TRSConj2.Q7.u_deepHole
#assert_standard_axioms TRSConj2.Q7.u_not_standard
