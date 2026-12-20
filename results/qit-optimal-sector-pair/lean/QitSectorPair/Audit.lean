import QitSectorPair.Pair

/-!
# Axiom audit

`#assert_standard_axioms foo` walks the transitive dependencies of `foo` with
`Lean.collectAxioms` and fails the build if any axiom other than `propext`, `Classical.choice`
and `Quot.sound` appears, in particular `sorryAx`. So `lake build` succeeding certifies that the
theorems below use only Lean's three standard axioms. The headlines are `QIT.thmC_67`,
`QIT.thmC_100`, `QIT.thmD1` and `QIT.thmD2` in `QitSectorPair/Pair.lean`.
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

#assert_standard_axioms QIT.thmC_67
#assert_standard_axioms QIT.thmC_100
#assert_standard_axioms QIT.thmCG
#assert_standard_axioms QIT.factsC_67
#assert_standard_axioms QIT.factsC_100
#assert_standard_axioms QIT.thetaC_sanity
#assert_standard_axioms QIT.not_factsC_66
#assert_standard_axioms QIT.thmD1
#assert_standard_axioms QIT.thmD2
#assert_standard_axioms QIT.parts5_spec
#assert_standard_axioms QIT.parts5_spec_d
#assert_standard_axioms QIT.hook_eq_weyl
#assert_standard_axioms QIT.weylDim_sanity
#assert_standard_axioms QIT.q_sanity_642
