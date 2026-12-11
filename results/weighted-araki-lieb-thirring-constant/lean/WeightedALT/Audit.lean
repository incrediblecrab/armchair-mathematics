import WeightedALT.Main
import WeightedALT.Sharp
import WeightedALT.Subadditivity
import WeightedALT.SubadditivityM2

/-!
# Axiom audit

`#assert_standard_axioms foo` walks the transitive dependencies of `foo` with
`Lean.collectAxioms` and fails the build if any axiom other than `propext`, `Classical.choice`
and `Quot.sound` appears, in particular `sorryAx`. So `lake build` succeeding certifies that the
theorems below use only Lean's three standard axioms. The inequality is
`WeightedALT.weighted_ALT` in `WeightedALT/Main.lean`; the sharpness of its constant is
`WeightedALT.sharp` in `WeightedALT/Sharp.lean`. The second result, the bound on the subadditivity
constant of the square root (item 12 at p = 1/2), is `WeightedALT.Subadditivity.cT_le` in
`WeightedALT/Subadditivity.lean`; its value on M₂(ℂ), c_{1/2}^T(ρ) = t_{1/2}(κ), is
`WeightedALT.SubadditivityM2.cT_eq_t` in `WeightedALT/SubadditivityM2.lean`.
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
#assert_standard_axioms WeightedALT.Subadditivity.core
#assert_standard_axioms WeightedALT.Subadditivity.subadd_of_sq
#assert_standard_axioms WeightedALT.Subadditivity.subadd_sqrt
#assert_standard_axioms WeightedALT.Subadditivity.quotient_le
#assert_standard_axioms WeightedALT.Subadditivity.bddAbove_quotients
#assert_standard_axioms WeightedALT.Subadditivity.cT_le
#assert_standard_axioms WeightedALT.Subadditivity.one_le_cT
#assert_standard_axioms WeightedALT.Subadditivity.trace_mul_im_eq_zero
#assert_standard_axioms WeightedALT.Subadditivity.constant_one_fails
#assert_standard_axioms WeightedALT.Subadditivity.spectrum_eq_range
#assert_standard_axioms WeightedALT.Subadditivity.exists_extremes
#assert_standard_axioms WeightedALT.Subadditivity.cT_bounds
#assert_standard_axioms WeightedALT.Subadditivity.mem_quotients_of_sq
#assert_standard_axioms WeightedALT.Subadditivity.one_lt_cT
#assert_standard_axioms WeightedALT.Subadditivity.kantorovich_le
#assert_standard_axioms WeightedALT.Subadditivity.const_symm
#assert_standard_axioms WeightedALT.SubadditivityM2.real_main
#assert_standard_axioms WeightedALT.SubadditivityM2.key2
#assert_standard_axioms WeightedALT.SubadditivityM2.rank_one
#assert_standard_axioms WeightedALT.SubadditivityM2.main_ineq
#assert_standard_axioms WeightedALT.SubadditivityM2.bound_t
#assert_standard_axioms WeightedALT.SubadditivityM2.cT_le_t
#assert_standard_axioms WeightedALT.SubadditivityM2.t_le_cT
#assert_standard_axioms WeightedALT.SubadditivityM2.cT_eq_t
