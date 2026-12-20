import ConvertibleGoods.FourConversions
import ConvertibleGoods.FirstInstance

/-!
# Axiom audit

`#assert_standard_axioms foo` walks the transitive dependencies of `foo` with `Lean.collectAxioms` and fails the build if any axiom other than `propext`, `Classical.choice` and `Quot.sound` appears, in particular `sorryAx`. So `lake build` succeeding certifies that the theorems below use only Lean's three standard axioms. The headline is `ConvertibleGoods.worst_case4` in `ConvertibleGoods/FourConversions.lean`, with `ConvertibleGoods.threshold4` and `ConvertibleGoods.threshold3`; `ConvertibleGoods.worst_case_exact` in `ConvertibleGoods/Headline.lean` is the earlier result for `1/5 ≤ α < 1/2`.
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

#assert_standard_axioms ConvertibleGoods.core
#assert_standard_axioms ConvertibleGoods.two_suffice
#assert_standard_axioms ConvertibleGoods.root_exists
#assert_standard_axioms ConvertibleGoods.needs_three
#assert_standard_axioms ConvertibleGoods.three_suffice
#assert_standard_axioms ConvertibleGoods.threshold
#assert_standard_axioms ConvertibleGoods.needs_two
#assert_standard_axioms ConvertibleGoods.bound_eq_three
#assert_standard_axioms ConvertibleGoods.coreK
#assert_standard_axioms ConvertibleGoods.k_suffice
#assert_standard_axioms ConvertibleGoods.prop5
#assert_standard_axioms ConvertibleGoods.three_conv
#assert_standard_axioms ConvertibleGoods.three_conv_via_ceiling
#assert_standard_axioms ConvertibleGoods.worst_case_three
#assert_standard_axioms ConvertibleGoods.exact_three
#assert_standard_axioms ConvertibleGoods.worst_case_exact
#assert_standard_axioms ConvertibleGoods.cut_choose
#assert_standard_axioms ConvertibleGoods.ef_identical
#assert_standard_axioms ConvertibleGoods.core3
#assert_standard_axioms ConvertibleGoods.three_suffice_small
#assert_standard_axioms ConvertibleGoods.needs_four
#assert_standard_axioms ConvertibleGoods.threshold3
#assert_standard_axioms ConvertibleGoods.worst_case_small
#assert_standard_axioms ConvertibleGoods.core4
#assert_standard_axioms ConvertibleGoods.four_suffice_small
#assert_standard_axioms ConvertibleGoods.needs_five
#assert_standard_axioms ConvertibleGoods.threshold4
#assert_standard_axioms ConvertibleGoods.worst_case4
#assert_standard_axioms ConvertibleInterval.bound_eq_three
#assert_standard_axioms ConvertibleInterval.needs_three
#assert_standard_axioms ConvertibleInterval.three_suffice
