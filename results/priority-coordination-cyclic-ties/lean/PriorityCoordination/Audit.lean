import PriorityCoordination.Witness
import PriorityCoordination.Triangle

/-!
# Axiom audit

`#assert_standard_axioms foo` walks the transitive dependencies of `foo` with
`Lean.collectAxioms` and fails the build if any axiom other than `propext`, `Classical.choice`
and `Quot.sound` appears, in particular `sorryAx`. So `lake build` succeeding certifies that the
theorems below use only Lean's three standard axioms. The statement is
`PriorityCoordination.UniversalCyclicExtension` in `PriorityCoordination/Statement.lean`; its
refutations are `PriorityCoordination.not_universalCyclicExtension` (the bound) and
`PriorityCoordination.not_universalCyclicExtension_equality` (the equality case).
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

#assert_standard_axioms PriorityCoordination.rhoPot_gt_of_certificate
#assert_standard_axioms PriorityCoordination.rhoPot_eq_of_potential
#assert_standard_axioms PriorityCoordination.normSq_u4
#assert_standard_axioms PriorityCoordination.resid_phi4
#assert_standard_axioms PriorityCoordination.certificate4
#assert_standard_axioms PriorityCoordination.rhoPot_o4_gt
#assert_standard_axioms PriorityCoordination.not_universalCyclicExtension
#assert_standard_axioms PriorityCoordination.rhoPot_o4
#assert_standard_axioms PriorityCoordination.rhoPot_o3
#assert_standard_axioms PriorityCoordination.not_universalCyclicExtension_equality
