import RainbowPetersen.Main
import RainbowPetersen.Sanity

/-!
# Axiom audit

`#assert_standard_axioms foo` walks the transitive dependencies of `foo` with `Lean.collectAxioms` and fails the build if any axiom other than `propext`, `Classical.choice` and `Quot.sound` appears, in particular `sorryAx`. So `lake build` succeeding certifies that the theorems below use only Lean's three standard axioms. The lower bound 6t + 3 is `RainbowPetersen.singleton_rainbow3_lower_bound` in `RainbowPetersen/Main.lean`; the check that the definitions are not vacuous is `RainbowPetersen.bound_fails_at_t1` in `RainbowPetersen/Sanity.lean`.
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

#assert_standard_axioms RainbowPetersen.endgame
#assert_standard_axioms RainbowPetersen.kernel
#assert_standard_axioms RainbowPetersen.support_core
#assert_standard_axioms RainbowPetersen.support
#assert_standard_axioms RainbowPetersen.valid_of_isRDF
#assert_standard_axioms RainbowPetersen.pad
#assert_standard_axioms RainbowPetersen.singleton_rainbow3_lower_bound
#assert_standard_axioms RainbowPetersen.f61_rdf
#assert_standard_axioms RainbowPetersen.f61_weight
#assert_standard_axioms RainbowPetersen.bound_fails_at_t1
