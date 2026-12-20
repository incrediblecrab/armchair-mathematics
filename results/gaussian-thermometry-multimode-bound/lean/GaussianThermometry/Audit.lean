import GaussianThermometry.Main
import GaussianThermometry.RelaxedLemma

/-!
# Axiom audit

`#assert_standard_axioms foo` walks the transitive dependencies of `foo` with
`Lean.collectAxioms` and fails the build if any axiom other than `propext`, `Classical.choice`
and `Quot.sound` appears, in particular `sorryAx`. So `lake build` succeeding certifies that the
theorems below use only Lean's three standard axioms. The statement is
`GaussianThermometry.MultimodeBound` in `GaussianThermometry/Statement.lean`; its proof is
`GaussianThermometry.multimodeBound`.

The last two lines audit the remark in `GaussianThermometry/RelaxedLemma.lean`, that the paper's relaxed lemma fails at N′ = 9.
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

#assert_standard_axioms GaussianThermometry.Γ_add_le
#assert_standard_axioms GaussianThermometry.dd_add_le
#assert_standard_axioms GaussianThermometry.sum_bound
#assert_standard_axioms GaussianThermometry.trace_response
#assert_standard_axioms GaussianThermometry.trace_quadratic
#assert_standard_axioms GaussianThermometry.core
#assert_standard_axioms GaussianThermometry.cov_isUnit
#assert_standard_axioms GaussianThermometry.fisher_le
#assert_standard_axioms GaussianThermometry.homodyne_lagrangian
#assert_standard_axioms GaussianThermometry.multimodeBound
#assert_standard_axioms RelaxedS33.not_relaxedLemma_nine
#assert_standard_axioms RelaxedS33.not_forall_relaxedLemma
