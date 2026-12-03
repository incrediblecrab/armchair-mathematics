import StapledonEhrhart.Main

/-!
# Axiom audit

`#assert_standard_axioms foo` walks the transitive dependencies of `foo` with
`Lean.collectAxioms` and fails the build if any axiom other than `propext`, `Classical.choice`
and `Quot.sound` appears, in particular `sorryAx`. So `lake build` succeeding certifies that the
theorems below use only Lean's three standard axioms. The statement is in
`StapledonEhrhart/Statement.lean`; the refutation is `Stapledon122.not_conjecture122`.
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
#assert_standard_axioms Stapledon122.isSetup
#assert_standard_axioms Stapledon122.mem_iff
#assert_standard_axioms Stapledon122.phi_conj
#assert_standard_axioms Stapledon122.ehrhart_of_params
#assert_standard_axioms Stapledon122.phiSeries_rep
#assert_standard_axioms Stapledon122.phi_eq
#assert_standard_axioms Stapledon122.effective
#assert_standard_axioms Stapledon122.phi_sum
#assert_standard_axioms Stapledon122.not_conjecture122
