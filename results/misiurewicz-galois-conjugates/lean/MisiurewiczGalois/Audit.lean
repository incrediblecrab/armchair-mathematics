import MisiurewiczGalois.Main

/-!
# Axiom audit

`#assert_standard_axioms foo` walks the transitive dependencies of `foo` with `Lean.collectAxioms` and fails the build if any axiom other than `propext`, `Classical.choice` and `Quot.sound` appears, in particular `sorryAx`. So `lake build` succeeding certifies that the theorems below use only Lean's three standard axioms. The headline is `Misiurewicz.question_1_1_fails` in `MisiurewiczGalois/Main.lean`.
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

#assert_standard_axioms Misiurewicz.Case54.explicit_counterexample
#assert_standard_axioms Misiurewicz.Uniform.uniform_tip_misiurewicz
#assert_standard_axioms Misiurewicz.Uniform.uniform_nonMisiurewicz_conjugate
#assert_standard_axioms Misiurewicz.Uniform.uniform_counterexample
#assert_standard_axioms Misiurewicz.question_1_1_negative
#assert_standard_axioms Misiurewicz.question_1_1_negative_54
#assert_standard_axioms Misiurewicz.question_1_1_negative_odd
#assert_standard_axioms Misiurewicz.question_1_1_fails
