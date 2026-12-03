import ChenCluster.Disproof
import ChenCluster.Witness2

/-!
# Axiom audit

`#assert_standard_axioms foo` walks the transitive dependencies of `foo` with
`Lean.collectAxioms` and fails the build if any axiom other than `propext`, `Classical.choice`
and `Quot.sound` appears, in particular `sorryAx`. So `lake build` succeeding certifies that the
theorems below use only Lean's three standard axioms. Whether the statement says what the paper
says is checked by reading `ChenCluster/Statement.lean`.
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

#assert_standard_axioms ChenCluster.run_spec
#assert_standard_axioms ChenCluster.allOK0
#assert_standard_axioms ChenCluster.M0_eq
#assert_standard_axioms ChenCluster.truncPow_spec
#assert_standard_axioms ChenCluster.c0_at
#assert_standard_axioms ChenCluster.expansion_unique
#assert_standard_axioms ChenCluster.not_laurentLogConcave_M0
#assert_standard_axioms ChenCluster.typeA_B0
#assert_standard_axioms ChenCluster.not_conjecture511
#assert_standard_axioms ChenCluster.back_step
#assert_standard_axioms ChenCluster.truncFrom_spec
#assert_standard_axioms ChenCluster.ex19
#assert_standard_axioms ChenCluster.cU_at
#assert_standard_axioms ChenCluster.not_unimodal_cU
#assert_standard_axioms ChenCluster.not_conjecture511U
#assert_standard_axioms ChenCluster.back_chain
#assert_standard_axioms ChenCluster.unimodalIn_comp
#assert_standard_axioms ChenCluster.seed_dependence_logConcave
#assert_standard_axioms ChenCluster.seed_dependence_unimodal
#assert_standard_axioms ChenCluster.not_seedIndependence
