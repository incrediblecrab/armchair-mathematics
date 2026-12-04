import NormalHirsch.Question93
import NormalHirsch.Beyond105
import NormalHirsch.Dim3
import NormalHirsch.Dim4
import NormalHirsch.Dim5
import NormalHirsch.Dim6

/-!
# Axiom audit

`#assert_standard_axioms foo` walks the transitive dependencies of `foo` with
`Lean.collectAxioms` and fails the build if any axiom other than `propext`, `Classical.choice`
and `Quot.sound` appears, in particular `sorryAx`. So `lake build` succeeding certifies that the
theorems below use only Lean's three standard axioms. Whether the statements say what the paper
says is checked by reading `NormalHirsch.Question93`, `NormalHirsch.Question93Dim3`,
`NormalHirsch.Beyond105`, `NormalHirsch.Question93At` and the definitions in
`NormalHirsch/Question93.lean`.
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

#assert_standard_axioms NormalHirsch.not_question93
#assert_standard_axioms NormalHirsch.chain5_spec
#assert_standard_axioms NormalHirsch.exists_two_complex_beyond_105
#assert_standard_axioms NormalHirsch.beyond105
#assert_standard_axioms NormalHirsch.witness3_spec
#assert_standard_axioms NormalHirsch.question93Dim3_of_question93
#assert_standard_axioms NormalHirsch.not_question93_dim3
#assert_standard_axioms NormalHirsch.question93At_of_question93
#assert_standard_axioms NormalHirsch.witness4_spec
#assert_standard_axioms NormalHirsch.not_question93_dim4
#assert_standard_axioms NormalHirsch.witness5_spec
#assert_standard_axioms NormalHirsch.not_question93_dim5
#assert_standard_axioms NormalHirsch.witness6_spec
#assert_standard_axioms NormalHirsch.not_question93_dim6
