import HeTree.Basic
import HeTree.Move
import HeTree.Swap
import HeTree.Order
import HeTree.CompleteTree
import HeTree.Iso
import HeTree.Theorem1
import HeTree.Referee
import HeTree.MultiMove
import HeTree.Theorem2
import HeTree.Terminal
import HeTree.TermMove
import HeTree.Theorem3
import HeTree.Audit

/-!
# Zixuan He's Theorem 1, checked in Lean: the complete Δ-ary tree minimises the distance spectral radius

Root module. This package is a Lean 4 / Mathlib check of **Theorem 1** of

  Zixuan He, "Greedy breadth-first trees minimise distance spectral radii",
  Zenodo, version 1.0, doi:10.5281/zenodo.24871086 (December 5, 2026),

which settles Conjecture 4.2 of D. Stevanović and A. Ilić, "Distance spectral radius of trees
with fixed maximum degree", Electronic Journal of Linear Algebra 20 (2010), 168–179 (as cited in
arXiv:2610.34114v1): for `n ≥ 3` and `2 ≤ Δ ≤ n - 1`, the complete `Δ`-ary tree is the unique
minimiser, up to isomorphism, of the distance spectral radius among `n`-vertex trees with
maximum degree at most `Δ`, and it has maximum degree exactly `Δ`.

**The theorem and its proof are Zixuan He's.** The inverse formula `D⁻¹ = -L/2 + ττᵀ/(2(n-1))`
is R. L. Graham and L. Lovász's. This package contributes the machine check only. The headline
statement is `HeTree.he_theorem1` in `HeTree/Theorem1.lean` (and `HeTree.he_theorem1'` in terms of
the number `specRadius`); `HeTree.Referee.he_theorem1_anyV` in `HeTree/Referee.lean` is the same
for trees on any finite vertex type.

Modules, following the paper:
* `HeTree/Basic.lean`, Section 2.1: `graham_lovasz` (equation (2)), `recip_rayleigh`,
  `recip_rayleigh_eq` (equation (3)); Section 2.2: `potential_step` (equation (4)), `rooted_mono`,
  `branch_ge`; and `perron_exists`, a positive eigenpair (textbook Perron–Frobenius existence).
* `HeTree/Move.lean`, Section 2.3: `branch_tau` (equation (1)), `move_lt`, `move_strict`
  (equations (7) and (8), one branch).
* `HeTree/Swap.lean`: `swap_form` (equation (5)), `swap_strict` (the content of (6)).
* `HeTree/Order.lean`: `bfs_order` (the breadth-first listing, end of Section 2.2).
* `HeTree/CompleteTree.lean`: `completeTree` in breadth-first labels, `completeTree_isTree`,
  `completeTree_degree_le`, `completeTree_degree_root`.
* `HeTree/Iso.lean`: `iso_of_order` (the last step of the proof of Theorem 1).
* `HeTree/Theorem1.lean`, Section 3: `minimiser_iso`, `he_theorem1`, `he_theorem1'`.
* `HeTree/Referee.lean`: the statement review's checks.
* `HeTree/MultiMove.lean`, Section 2.3: the move of `h` branches at once, `mm_isTree`, `mm_form`,
  `mm_strict` (used only by Theorem 2).
* `HeTree/Theorem2.lean`: `greedyTree` (Goubko's greedy breadth-first tree), `minimiser_iso2`,
  `he_theorem2`, `he_theorem2'` (He's Theorem 2, Goubko's Conjecture 1).
* `HeTree/Terminal.lean`, Section 5: `leaves`, `tdm` (`C = D_FF`), `IsTermSpectralRadius`;
  `term_rayleigh`, `term_rayleigh_eq` (equation (11)), `term_test_vector`, `term_perron`,
  `leaf_half` (equation (12)), `two_leaves_term` (the two-leaf class).
* `HeTree/TermMove.lean`, Section 6: `term_swap_strict` (the terminal swap (6)), `term_mm_strict`
  (the exchange (13) and its equality case), `term_F2`, `term_F3`.
* `HeTree/Theorem3.lean`: `minimiser_iso3`, `he_theorem3` (He's Theorem 3, Goubko's Conjecture 2:
  the greedy tree attains the minimum terminal distance spectral radius) and, beyond He's
  statement, `he_theorem3_unique` (with at least three leaves every minimiser is isomorphic to the
  greedy tree).
* `HeTree/Audit.lean`: fails the build if a listed theorem depends on `sorryAx` or on an axiom
  other than `propext`, `Classical.choice` and `Quot.sound`.

Where the formalisation takes a different route to the same statement (all noted in place):
the reciprocal Rayleigh bound (3) is proved by an exact identity instead of an inertia count;
the tie case of the move (equation (8)) is settled inside `Q` (the `u`-coordinate of `Q'x - x/ρ`
is `-(Σ_{branch} x)/ρ ≠ 0`) instead of comparing rows of `D'x` and `Dx`; the existence of a
positive eigenpair (Perron–Frobenius, textbook) is proved from scratch by maximising the
quadratic form on a compact set.  For Theorem 3, equation (11) and its equality case come from an
exact identity instead of an inertia argument, and the exchange step replaces He's lexicographic
choice of a minimiser and his internal-root step with a direct analysis of the equality case
(`term_mm_strict`), which also yields `he_theorem3_unique`.
-/
