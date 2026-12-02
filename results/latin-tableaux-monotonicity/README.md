# Already known: adding a box to a row other than the last can lower the Latin tableaux count

**Witness:** LT(6, 6, 4, 3, 3, 1) = 64 < 88 = LT(6, 6, 4, 3, 2, 1), although (6,6,4,3,3,1) is (6,6,4,3,2,1) plus one box and both are wide.

**Already known.** Conjecture 6.1 was refuted on November 27, 2026 in the public repository [kolinhuang0427/open-math-results](https://github.com/kolinhuang0427/open-math-results/tree/main/targets/daugherty-2610.29291-conj6.1), by exact computation. Its headline counterexample is the pair the paper itself names on page 12, (6, 5, 5, 3, 2, 1) to (6, 5, 5, 3, 3, 1), where the count drops from 56 to 32; our pair, 88 to 64, is listed there as an additional counterexample. We found the pair independently on December 2, 2026. The Lean proof below, which builds on GitHub Actions with only the standard axioms, is our own independent machine check; this folder claims nothing new.

**In plain words:** A Latin tableau fills a staircase-like grid of boxes so that row i holds the numbers 1 to (its length), each exactly once, and no number repeats down a column. A recent paper guesses that lengthening one row other than the last by a single box never reduces the number of such fillings, as long as both shapes are of a balanced kind it calls "wide". A computer count finds two wide shapes of 22 and 23 boxes where adding one box takes the count from 88 down to 64. So the guess is false as stated.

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

## Lean

`lean/` is a Lake project on the repository's pin (Lean v4.33.1, Mathlib 0df444a360ea). `LatinTableaux/Main.lean` states Conjecture 6.1 from the paper's definitions:

- A partition is a `List ℕ`: weakly decreasing and positive.
- `conj` is the conjugate, with λ′_i = |{j : λ_j ≥ i}|.
- `Dominates` compares partial sums for every i ∈ [ℓ(λ)].
- `Wide λ`: µ ⪰ µ′ for every `µ` obtained by deleting rows, that is every `List.Sublist`.
- `IsLatinTableau λ T`: row i of T is a permutation of 1, …, λ_i, and two rows never share an entry in a common column.
- `LT λ` is the `Set.ncard` of the set of such T.
- `Conjecture61` quantifies over all partitions, with the paper's i ∈ [ℓ(λ) − 1] written as the 0-indexed row i with i + 1 < ℓ(λ).

The counts come from a verified search. `gen` builds fillings from the last row up, and each new row is a permutation of 1, …, λ_i with no column clash against the rows below. `mem_gen` proves that every Latin tableau is generated. `LT_eq_card` therefore reduces LT to the number of distinct generated fillings that pass the definition, which `decide +kernel` evaluates.

The theorems:

- `LT_lam`: LT(6,6,4,3,3,1) = 64.
- `LT_mu`: LT(6,6,4,3,2,1) = 88.
- `wide_lam` and `wide_mu`: both partitions are wide.
- `not_conjecture61`: Conjecture 6.1 is false.

`LatinTableaux/Audit.lean` fails the build if any of these theorems depends on `sorryAx` or on an axiom other than `propext`, `Classical.choice` and `Quot.sound`. Output of the audit in the repository's Lean build on main (`lean.yml`, GitHub Actions run 46967257348, December 2, 2026):

```
LatinTableaux61.LT_lam depends on: [propext, Classical.choice, Quot.sound]
LatinTableaux61.LT_mu depends on: [propext, Classical.choice, Quot.sound]
LatinTableaux61.wide_lam depends on: [propext, Classical.choice, Quot.sound]
LatinTableaux61.wide_mu depends on: [propext, Classical.choice, Quot.sound]
LatinTableaux61.not_conjecture61 depends on: [propext, Classical.choice, Quot.sound]
```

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
- kolinhuang0427/open-math-results, [targets/daugherty-2610.29291-conj6.1](https://github.com/kolinhuang0427/open-math-results/tree/main/targets/daugherty-2610.29291-conj6.1) (November 27, 2026): refutes Conjecture 6.1 by exact computation, with the paper's own pair (56 to 32) as its headline and our pair (88 to 64) among its additional counterexamples. Credited at the top.
- An earlier web search for the conjecture with "counterexample" found nothing on it; it missed the record above.

## Credit

Conjecture 6.1 and the definitions are due to Spencer Daugherty, Michaela Fahnestock, Shawn Huxtable, Michael Larson, Nourah Al Munayes and Storey Peacock. The witness was found by an automated search.

Found by the arXiv sweep (../arxiv-sweeps/) and checked by hand; not refereed.
