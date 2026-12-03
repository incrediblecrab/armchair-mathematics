import HallLittlewoodSchur.Disproof
import HallLittlewoodSchur.Makhlin

/-!
# Axiom audit

`#assert_standard_axioms foo` walks the transitive dependencies of `foo` with
`Lean.collectAxioms` and fails the build if any axiom other than `propext`, `Classical.choice`
and `Quot.sound` appears, in particular `sorryAx`. So `lake build` succeeding certifies that the
theorems below use only Lean's three standard axioms. Whether the statements say what Makhlin and
Stanley wrote is checked by reading `HallLittlewoodSchur/Statement.lean`. The audit cannot see
hypotheses: `not_makhlinMonomial_of_witnessValue` assumes `WitnessValue`, which is not proved.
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

#assert_standard_axioms HallLittlewoodSchur.vdm_mul_P
#assert_standard_axioms HallLittlewoodSchur.vdm_mul_schur
#assert_standard_axioms HallLittlewoodSchur.altEval_spec
#assert_standard_axioms HallLittlewoodSchur.altEval_sum
#assert_standard_axioms HallLittlewoodSchur.coeff_target
#assert_standard_axioms HallLittlewoodSchur.Cf_partition
#assert_standard_axioms HallLittlewoodSchur.not_stanleyConjecture
#assert_standard_axioms HallLittlewoodSchur.vdm_mul_iff
#assert_standard_axioms HallLittlewoodSchur.admissible_lam12
#assert_standard_axioms HallLittlewoodSchur.not_makhlinMonomial_of_witnessValue
#assert_standard_axioms HallLittlewoodSchur.vdm_mul_p3
#assert_standard_axioms HallLittlewoodSchur.P_lam3
