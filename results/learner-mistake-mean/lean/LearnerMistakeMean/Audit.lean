import LearnerMistakeMean.Main
import LearnerMistakeMean.Randomised
import LearnerMistakeMean.RandomisedRL

/-!
# Axiom audit

`#assert_standard_axioms foo` walks the transitive dependencies of `foo` with `Lean.collectAxioms`
and fails the build if any axiom other than `propext`, `Classical.choice` and `Quot.sound` appears,
in particular `sorryAx`. Whether the statement says what the paper says is checked by reading
`LearnerMean.Problem4At` and the definitions it uses at the top of `LearnerMistakeMean/Main.lean`, and
the two variants' statements `RandLdimVariantAt` and `RLOptimalVariantAt` with their definitions in
`LearnerMistakeMean/Randomised.lean` and `LearnerMistakeMean/RandomisedRL.lean`.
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

#assert_standard_axioms LearnerMean.not_problem4At_24
#assert_standard_axioms LearnerMean.not_problem4
#assert_standard_axioms LearnerMean.Randomised.randLdimVariant_24
#assert_standard_axioms LearnerMean.Randomised.rl_mean_eq
#assert_standard_axioms LearnerMean.Randomised.rl_bound24
#assert_standard_axioms LearnerMean.Randomised.not_rlOptimalVariant_3
#assert_standard_axioms LearnerMean.Randomised.not_rlOptimalVariant
#assert_standard_axioms LearnerMean.Randomised.rl_value_3
#assert_standard_axioms LearnerMean.Randomised.rlOptimal_iff_3
