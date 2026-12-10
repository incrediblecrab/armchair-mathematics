import QuantumRACSharing.Sharp
import QuantumRACSharing.Final
import QuantumRACSharing.Main

/-!
# Axiom audit

`#assert_standard_axioms foo` walks the transitive dependencies of `foo` with
`Lean.collectAxioms` and fails the build if any axiom other than `propext`, `Classical.choice`
and `Quot.sound` appears, in particular `sorryAx`. Only finished modules are imported here.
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

#assert_standard_axioms QuantumRAC.noSharedAdvantage_of_sharingBound
#assert_standard_axioms QuantumRAC.sharp_four
#assert_standard_axioms QuantumRAC.pauli_anticomm
#assert_standard_axioms QuantumRAC.hermitian_decomp
#assert_standard_axioms QuantumRAC.psd_bloch
#assert_standard_axioms QuantumRAC.channelConstraint
#assert_standard_axioms QuantumRAC.reduction
#assert_standard_axioms QuantumRAC.meanNorm_le_beta
#assert_standard_axioms QuantumRAC.classicalValue_eq
#assert_standard_axioms QuantumRAC.beta_succ_of_even
#assert_standard_axioms QuantumRAC.ellipsoidBound_odd
#assert_standard_axioms QuantumRAC.sharingBound_of_ellipsoidBound
#assert_standard_axioms QuantumRAC.sqrt_le_smooth
#assert_standard_axioms QuantumRAC.smooth_convex
#assert_standard_axioms QuantumRAC.smooth_mono
#assert_standard_axioms QuantumRAC.linear_le_beta_sqrt
#assert_standard_axioms QuantumRAC.signMean_le_vertexExp
#assert_standard_axioms QuantumRAC.signExp_eq_sum
#assert_standard_axioms QuantumRAC.ellipsoidBound_of_smoothCert
#assert_standard_axioms QuantumRAC.smoothCert_of_certOK
#assert_standard_axioms QuantumRAC.ellipsoidBound_mid
#assert_standard_axioms QuantumRAC.sharingBound_10_99
#assert_standard_axioms QuantumRAC.noSharedAdvantage_10_99
#assert_standard_axioms QuantumRAC.appendChoi_isChannel
#assert_standard_axioms QuantumRAC.traceOutB2_append
#assert_standard_axioms QuantumRAC.traceOutB1_append
#assert_standard_axioms QuantumRAC.ellipsoidBound_8
#assert_standard_axioms QuantumRAC.ellipsoidBound_large
#assert_standard_axioms QuantumRAC.ellipsoidBound_ge8
#assert_standard_axioms QuantumRAC.sharingBound_ge8
#assert_standard_axioms QuantumRAC.ellipsoidBound_4
#assert_standard_axioms QuantumRAC.ellipsoidBound_6
#assert_standard_axioms QuantumRAC.ellipsoidBound_even
#assert_standard_axioms QuantumRAC.sharingBound
#assert_standard_axioms QuantumRAC.noSharedAdvantage

#print axioms QuantumRAC.ellipsoidBound_8
#print axioms QuantumRAC.ellipsoidBound_large
#print axioms QuantumRAC.ellipsoidBound_ge8
#print axioms QuantumRAC.sharingBound_ge8
#print axioms QuantumRAC.ellipsoidBound_4
#print axioms QuantumRAC.ellipsoidBound_6
#print axioms QuantumRAC.ellipsoidBound_even
#print axioms QuantumRAC.sharingBound
#print axioms QuantumRAC.noSharedAdvantage
