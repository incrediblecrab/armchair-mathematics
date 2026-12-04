import QuantumRACSharing.Sharp
import QuantumRACSharing.Bloch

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
