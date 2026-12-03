import HlavinkaWeakBoolean.Family

/-!
# Axiom audit

`#assert_standard_axioms foo` walks the transitive dependencies of `foo` with
`Lean.collectAxioms` and fails the build if any axiom other than `propext`, `Classical.choice`
and `Quot.sound` appears, in particular `sorryAx`. So `lake build` succeeding certifies that the
theorems below use only Lean's three standard axioms. Whether the statements say what the paper
says is checked by reading the definitions in `HlavinkaWeakBoolean/Main.lean` (the statement) and `HlavinkaWeakBoolean/Family.lean` (the family).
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

#assert_standard_axioms Hlavinka55.weakBoolean_w
#assert_standard_axioms Hlavinka55.not_weakBoolean_w'
#assert_standard_axioms Hlavinka55.contains_w_w'
#assert_standard_axioms Hlavinka55.not_isPatternAvoidanceCondition_three
#assert_standard_axioms Hlavinka55.not_conjecture55
#assert_standard_axioms Hlavinka55.wk_apply
#assert_standard_axioms Hlavinka55.wp_apply
#assert_standard_axioms Hlavinka55.contains_wk_wp
#assert_standard_axioms Hlavinka55.weakBoolean_wk
#assert_standard_axioms Hlavinka55.not_weakBoolean_wp
#assert_standard_axioms Hlavinka55.not_isPatternAvoidanceCondition
#assert_standard_axioms Hlavinka55.not_conjecture55_forall
