import WeightedALT.Main
import WeightedALT.Sharp

/-!
# Axiom audit

`#assert_standard_axioms foo` walks the transitive dependencies of `foo` with
`Lean.collectAxioms` and fails the build if any axiom other than `propext`, `Classical.choice`
and `Quot.sound` appears, in particular `sorryAx`. So `lake build` succeeding certifies that the
theorems below use only Lean's three standard axioms. The inequality is
`WeightedALT.weighted_ALT` in `WeightedALT/Main.lean`; the sharpness of its constant is
`WeightedALT.sharp` in `WeightedALT/Sharp.lean`.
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

#assert_standard_axioms WeightedALT.commutator_step
#assert_standard_axioms WeightedALT.quad_form
#assert_standard_axioms WeightedALT.core
#assert_standard_axioms WeightedALT.loewner_lower
#assert_standard_axioms WeightedALT.loewner_upper
#assert_standard_axioms WeightedALT.weighted_ALT_of_sq
#assert_standard_axioms WeightedALT.weighted_ALT
#assert_standard_axioms WeightedALT.trace_left_nonneg
#assert_standard_axioms WeightedALT.trace_right_nonneg
#assert_standard_axioms WeightedALT.violation_le
#assert_standard_axioms WeightedALT.kantorovich_eq
#assert_standard_axioms WeightedALT.order_is_loewner
#assert_standard_axioms WeightedALT.sqrt_eq_of_sq
#assert_standard_axioms WeightedALT.extremes_exist
#assert_standard_axioms WeightedALT.weighted_ALT_spectrum
#assert_standard_axioms WeightedALT.sides_real
#assert_standard_axioms WeightedALT.sharp_loewner
#assert_standard_axioms WeightedALT.ρ0_eig_top
#assert_standard_axioms WeightedALT.ρ0_eig_bot
#assert_standard_axioms WeightedALT.sharp_pq
#assert_standard_axioms WeightedALT.sharp
