import SchurSingleTest.Main
import SchurSingleTest.Extremal12

/-!
# Axiom audit

`#assert_standard_axioms foo` walks the transitive dependencies of `foo` with
`Lean.collectAxioms` and fails the build if any axiom other than `propext`, `Classical.choice`
and `Quot.sound` appears, in particular `sorryAx`. So `lake build` succeeding certifies that the
theorems below use only Lean's three standard axioms. Whether the statements say what the paper
says is checked by reading the definitions in `SchurSingleTest/Defs.lean`.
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

#assert_standard_axioms SchurSingleTest.Uniform.core
#assert_standard_axioms SchurSingleTest.Uniform.single_test_not_sufficient_ge21
#assert_standard_axioms SchurSingleTest.Uniform.single_test_fails_at_threshold
#assert_standard_axioms SchurSingleTest.K13.single_test_not_sufficient_13
#assert_standard_axioms SchurSingleTest.K14.single_test_not_sufficient_14
#assert_standard_axioms SchurSingleTest.K15.single_test_not_sufficient_15
#assert_standard_axioms SchurSingleTest.K16.single_test_not_sufficient_16
#assert_standard_axioms SchurSingleTest.single_test_not_sufficient_from_13
#assert_standard_axioms SchurSingleTest.single_test_not_preserving_extremal_12
