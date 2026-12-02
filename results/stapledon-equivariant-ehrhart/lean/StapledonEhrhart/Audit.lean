import StapledonEhrhart.Obstruction

/-!
# Axiom audit

`#assert_standard_axioms foo` walks the transitive dependencies of `foo` with
`Lean.collectAxioms` and fails the build if any axiom other than `propext`, `Classical.choice`
and `Quot.sound` appears, in particular `sorryAx`. So `lake build` succeeding certifies that the
theorems below use only Lean's three standard axioms. What they say, and what is left to
computation, is stated in `StapledonEhrhart/Obstruction.lean` and in the README.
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

#assert_standard_axioms Stapledon122.fixed_iff
#assert_standard_axioms Stapledon122.stab_sign_sum_nonneg
#assert_standard_axioms Stapledon122.sign_sum_nonneg
#assert_standard_axioms Stapledon122.sign_sum_nonneg_of_isPermutationCharacter
#assert_standard_axioms Stapledon122.phi1_sign_sum
#assert_standard_axioms Stapledon122.not_isPermutationCharacter_phi1
