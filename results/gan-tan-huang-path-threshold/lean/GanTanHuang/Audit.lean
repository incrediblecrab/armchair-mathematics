import GanTanHuang.General
import GanTanHuang.K49
import GanTanHuang.K78
import GanTanHuang.K123

/-!
# Axiom audit

`#assert_standard_axioms foo` walks the transitive dependencies of `foo` with
`Lean.collectAxioms` and fails the build if any axiom other than `propext`, `Classical.choice`
and `Quot.sound` appears, in particular `sorryAx`. So `lake build` succeeding certifies that the
theorems below use only Lean's three standard axioms. Whether the statements say what the paper
says is checked by reading them: `GanTanHuang17.Conjecture17At` and `K49Check.Conjecture17`.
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

#assert_standard_axioms GanTanHuang17.not_conjecture17At
#assert_standard_axioms GanTanHuang17.counterexample_all_d
#assert_standard_axioms GanTanHuang17.not_conjecture17At_4
#assert_standard_axioms GanTanHuang17.not_conjecture17At_5_6
#assert_standard_axioms GanTanHuang17.not_conjecture17At_of
#assert_standard_axioms GanTanHuang17.not_conjecture17
#assert_standard_axioms K49Check.not_conjecture17
#assert_standard_axioms GanTanHuang17.not_conjecture17At_7
#assert_standard_axioms GanTanHuang17.not_conjecture17At_8
#assert_standard_axioms GanTanHuang17.not_conjecture17At_ge4
#assert_standard_axioms GanTanHuang17.conjecture17At_1
#assert_standard_axioms GanTanHuang17.conjecture17At_2
#assert_standard_axioms GanTanHuang17.conjecture17At_3
#assert_standard_axioms GanTanHuang17.conjecture17At_le3
#assert_standard_axioms GanTanHuang17.conjecture17At_iff
