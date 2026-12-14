import HeTree.Theorem1
import HeTree.Referee
import HeTree.Theorem2
import HeTree.Theorem3

/-!
# Axiom audit

`#assert_standard_axioms foo` walks the transitive dependencies of `foo` with
`Lean.collectAxioms` and fails the build if any axiom other than `propext`, `Classical.choice`
and `Quot.sound` appears, in particular `sorryAx`. So `lake build` succeeding certifies that the
theorems below use only Lean's three standard axioms. The headline is `HeTree.he_theorem1` in
`HeTree/Theorem1.lean`.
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

#assert_standard_axioms HeTree.graham_lovasz
#assert_standard_axioms HeTree.graham_lovasz_inv
#assert_standard_axioms HeTree.branch_tau
#assert_standard_axioms HeTree.key_identity
#assert_standard_axioms HeTree.recip_rayleigh
#assert_standard_axioms HeTree.recip_rayleigh_eq
#assert_standard_axioms HeTree.pos_eigenvalue_le
#assert_standard_axioms HeTree.isDistSpectralRadius_of_pos
#assert_standard_axioms HeTree.perron_exists
#assert_standard_axioms HeTree.exists_isDistSpectralRadius
#assert_standard_axioms HeTree.potential_step
#assert_standard_axioms HeTree.rooted_mono
#assert_standard_axioms HeTree.branch_ge
#assert_standard_axioms HeTree.swap_form
#assert_standard_axioms HeTree.swap_strict
#assert_standard_axioms HeTree.move_lt
#assert_standard_axioms HeTree.move_strict
#assert_standard_axioms HeTree.bfs_order
#assert_standard_axioms HeTree.completeTree_isTree
#assert_standard_axioms HeTree.completeTree_degree_le
#assert_standard_axioms HeTree.completeTree_degree_root
#assert_standard_axioms HeTree.iso_of_order
#assert_standard_axioms HeTree.iso_specRadius
#assert_standard_axioms HeTree.degree_eq_ncard
#assert_standard_axioms HeTree.minimiser_iso
#assert_standard_axioms HeTree.he_theorem1
#assert_standard_axioms HeTree.specRadius_spec
#assert_standard_axioms HeTree.he_theorem1'
#assert_standard_axioms HeTree.Referee.fig1
#assert_standard_axioms HeTree.Referee.isEigenvalue_iff
#assert_standard_axioms HeTree.Referee.he_theorem1_anyV
#assert_standard_axioms HeTree.mm_isTree
#assert_standard_axioms HeTree.mm_form
#assert_standard_axioms HeTree.mm_strict
#assert_standard_axioms HeTree.deg_eq_of_antitone
#assert_standard_axioms HeTree.parent_pos
#assert_standard_axioms HeTree.minimiser_iso2
#assert_standard_axioms HeTree.he_theorem2
#assert_standard_axioms HeTree.he_theorem2'
#assert_standard_axioms HeTree.term_rayleigh
#assert_standard_axioms HeTree.term_rayleigh_eq
#assert_standard_axioms HeTree.term_test_vector
#assert_standard_axioms HeTree.isTerm_of_pair
#assert_standard_axioms HeTree.term_perron
#assert_standard_axioms HeTree.exists_isTermSpectralRadius
#assert_standard_axioms HeTree.leaf_half
#assert_standard_axioms HeTree.iso_isTermSpectralRadius
#assert_standard_axioms HeTree.two_leaves_term
#assert_standard_axioms HeTree.term_swap_strict
#assert_standard_axioms HeTree.term_mm_strict
#assert_standard_axioms HeTree.term_F2
#assert_standard_axioms HeTree.term_F3
#assert_standard_axioms HeTree.minimiser_iso3
#assert_standard_axioms HeTree.he_theorem3
#assert_standard_axioms HeTree.he_theorem3_unique
