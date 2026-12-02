# Monotonicity of Latin tableau counts under adding a box

**In plain words:** A Latin tableau fills a staircase-like grid of boxes so that row i holds the numbers 1 to (its length), each exactly once, and no number repeats down a column. A recent paper guesses that lengthening one row by a single box never reduces the number of such fillings, as long as both shapes are of a balanced kind it calls "wide". A computer count finds two wide shapes of 22 and 23 boxes where adding one box takes the count from 88 down to 64. So the guess is false as stated.

## The statement

From Spencer Daugherty, Michaela Fahnestock, Shawn Huxtable, Michael Larson, Nourah Al Munayes and Storey Peacock, *Counting and constructing Latin tableaux*, [arXiv:2610.29291v1](https://arxiv.org/abs/2610.29291v1), quoted from the rendered pages.

Page 12: "**Conjecture 6.1.** *If λ and µ are wide partitions where λ_i = µ_i + 1 for some i ∈ [ℓ(λ) − 1] and λ_j = µ_j when j ≠ i, then LT(λ) ≥ LT(µ).*" The paper adds: "The following two conjectures have been verified computationally for partitions of size n ≤ 22."

The definitions are as follows.

- Page 1: "A *Latin tableau* of shape λ and type λ′ is a diagram of λ filled with integers such that row i contains exactly the entries 1 through λ_i and no entry repeats within a column."
- Page 7: LT(λ) is "the number of Latin tableaux of shape λ and type λ′".
- Page 3: "We say that λ dominates µ, denoted λ ⪰ µ, if λ_1 + · · · + λ_i ≥ µ_1 + · · · µ_i for all i ∈ [ℓ(λ)]. We say µ is a subpartition of λ, denoted µ ⊆ λ, if µ can be obtained by deleting rows of λ." Then: "**Definition 2.2.** A partition λ is *wide* if µ ⪰ µ′ for all µ ⊆ λ."

## The witness and certificate

λ = (6, 6, 4, 3, 3, 1) and µ = (6, 6, 4, 3, 2, 1) differ only in row i = 5, and i lies in [ℓ(λ) − 1] = [5]. Both partitions are wide: every one of their 63 nonempty row selections dominates its conjugate.

The counts are **LT(λ) = 64 and LT(µ) = 88**. Since 64 < 88, the conclusion LT(λ) ≥ LT(µ) fails.

|λ| = 23 lies just outside the paper's verified range of n ≤ 22.

## How it was checked

`src/final_check.py` uses only the Python standard library.

- **Wideness.** Checked over all row subsets, and again over all sub-multisets of part sizes, with separate partial-sum code.
- **LT.** Counted by row-by-row backtracking, with every filling validated and checked to be distinct. Counted again by a column-by-column dynamic programme over the sets of entries already used in each row.
- **Anchors from the paper.** Both counting methods reproduce the 12 Latin squares of size 3 (Example 1.1) and the 576 tableaux of shape (6, 5, 4, 3, 3) (page 12). Both wideness tests reject (4, 1, 1) (page 3), and both find exactly the five wide partitions of 6 (Example 2.3).
- **Planted defects.** The validator rejects fillings with a repeated column entry. The dominance test rejects (1, 1) against (2).

Gate output on GitHub Actions (December 2, 2026): 15 of 15 checks passed.

## What is not claimed

This refutes Conjecture 6.1 only. Nothing is claimed about Conjecture 6.2, Conjecture 6.3 or the wide partition conjecture: both shapes here have Latin tableaux, as that conjecture predicts. The paper's proved monotonicity results in Section 5 concern other operations and are not affected.

## Prior work checked (December 2, 2026)

- arXiv lists only v1 of 2610.29291 (October 21, 2026).
- lefttosolve.com has no page for arxiv-2610.29291.
- On lefttosolve2/open-math-agents the only mention of the id is pull request [#157778](https://github.com/lefttosolve2/open-math-agents/pull/157778). It concerns Latin fillings for the wide partition conjecture and the paper's Theorem 3.2 and Conjecture 6.3, not Conjecture 6.1.
- A web search for the conjecture with "counterexample" found nothing on it.

## Credit

Conjecture 6.1 and the definitions are due to Spencer Daugherty, Michaela Fahnestock, Shawn Huxtable, Michael Larson, Nourah Al Munayes and Storey Peacock. The witness was found by an automated search.

Found by the arXiv sweep (../arxiv-sweeps/) and checked by hand; not refereed.
