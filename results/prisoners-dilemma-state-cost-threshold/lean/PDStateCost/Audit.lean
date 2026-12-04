import PDStateCost.Conjecture

/-!
# Axiom audit

`#assert_standard_axioms foo` walks the transitive dependencies of `foo` with
`Lean.collectAxioms` and fails the build if any axiom other than `propext`, `Classical.choice`
and `Quot.sound` appears, in particular `sorryAx`. So `lake build` succeeding certifies that the
theorems below use only Lean's three standard axioms. The statements are `PDStateCost.Conjecture`,
`PDStateCost.UpperBound` and `PDStateCost.Lam4Bound` in `PDStateCost/Statement.lean`; their proofs
are `PDStateCost.conjecture`, `PDStateCost.upper_bound` and `PDStateCost.lam4_bound`.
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

#assert_standard_axioms PDStateCost.exists_cycle
#assert_standard_axioms PDStateCost.payoff₁_eq
#assert_standard_axioms PDStateCost.payoff₁_swap
#assert_standard_axioms PDStateCost.simple_realize
#assert_standard_axioms PDStateCost.cw_bound
#assert_standard_axioms PDStateCost.lemma1
#assert_standard_axioms PDStateCost.BR.size_le
#assert_standard_axioms PDStateCost.no_merge
#assert_standard_axioms PDStateCost.matching_bound
#assert_standard_axioms PDStateCost.recurrent_comp
#assert_standard_axioms PDStateCost.alternation
#assert_standard_axioms PDStateCost.endgame
#assert_standard_axioms PDStateCost.upper_bound_aux
#assert_standard_axioms PDStateCost.upper_bound
#assert_standard_axioms PDStateCost.lam4_bound
#assert_standard_axioms PDStateCost.potential_bound
#assert_standard_axioms PDStateCost.alt_NE
#assert_standard_axioms PDStateCost.pw_NE
#assert_standard_axioms PDStateCost.no_RR
#assert_standard_axioms PDStateCost.prop4
#assert_standard_axioms PDStateCost.conjecture
