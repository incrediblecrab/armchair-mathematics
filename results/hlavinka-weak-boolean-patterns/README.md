# Is weak k-booleanness a pattern avoidance condition?

**Witness:** w = 5 6 4 3 7 11 10 9 8 2 1 is weak 3-boolean; its pattern w′ = 5 6 4 3 10 9 8 7 2 1 (delete the entry 7) is not, since inv(w′) = 28 > 27 = 3 × 9.

**In plain words:** A permutation can be built by repeatedly swapping neighbouring entries. A recent paper calls it "weak 3-boolean" if some shortest way of building it uses each kind of swap at most three times, and guesses that this property can be described by a list of forbidden patterns. Any property of that kind is inherited by every pattern inside a permutation. We found a permutation of 11 entries that has the property, but removing a single entry leaves one that does not. So the guess is false for k = 3.

## The statement

From Josephine Hlavinka, *Functorial Homological Mirror Symmetry for Acyclic Cluster Varieties*, [arXiv:2611.12751v1](https://arxiv.org/abs/2611.12751v1), quoted from the rendered pages 48–49.

"**Definition 5.2.** A permutation w ∈ S_n or positive braid word β ∈ Br_n^+ is called *weak k-boolean* if there exists a reduced word for w (resp. β) which only uses each elementary transposition s_1, ..., s_{n−1} (resp. σ_1, ..., σ_{n−1}) at most k times."

"**Conjecture 5.5.** *Weak k-booleanness is a pattern avoidance condition.*"

The paper uses the same test that we use. In Remark 5.3 it explains why Yibo Gao and Kaarel Hänni showed that strong (≥ 3)-booleanness is *not* a pattern avoidance condition: "the permutation 436512 is a subpattern of 4357612, and the former is not strong 3-boolean while the latter is." After Conjecture 5.5 it adds that "both 436512 and 4357612 are *weak* 3-boolean, so Gao and Hänni's example does not rule this conjecture out." A class defined by avoiding patterns contains every pattern of each of its members.

## The witness and certificate

**w = 5 6 4 3 7 11 10 9 8 2 1 ∈ S_11** has inv(w) = 30. The reduced word

s_10 s_9 s_10 s_4 s_5 s_1 s_2 s_3 s_4 s_5 s_1 s_2 s_3 s_4 s_6 s_7 s_8 s_9 s_10 s_5 s_6 s_7 s_8 s_9 s_6 s_7 s_1 s_2 s_8 s_3

has length 30 and uses **each of s_1, …, s_10 exactly three times**. So w is weak 3-boolean.

**Delete the entry 7** (position 5) and standardise. This gives the pattern w′ = 5 6 4 3 10 9 8 7 2 1 ∈ S_10, with **inv(w′) = 28**. Every reduced word for w′ has length 28. A word over s_1, …, s_9 that uses each letter at most three times has length at most 27. So w′ is not weak 3-boolean.

Weak 3-booleanness is therefore not closed under taking patterns, and it is not a pattern avoidance condition. Among the eleven single-entry deletions of w, only the deletion of 7 fails this count.

This is consistent with the paper's Lemma 5.4, which says w′ is weak (2k−2) = 4-boolean. It is also consistent with the refinement reported on page 49, which covers reduced words using one transposition only twice; ours uses every transposition three times.

## Lean

`lean/` is a Lake project on the repository's pin (Lean v4.36.0, Mathlib fc4f59e577fe). `HlavinkaWeakBoolean/Main.lean` states the conjecture from the paper's own definitions:

- `sw n i` is the elementary transposition s_(i+1), which swaps i and i + 1 in `Equiv.Perm (Fin n)`. A word is a list of letters with i + 1 < n, and its product is s_(a₁) ⋯ s_(aₗ).
- `IsReducedWord n w a`: the product of a is w, and no word with product w is shorter.
- `WeakBoolean k n w` (Definition 5.2): some reduced word for w uses each letter at most k times.
- `Contains σ p` is classical pattern containment: an order embedding f of positions with σ (f i) < σ (f j) ↔ p i < p j.
- `IsPatternAvoidanceCondition P`: there is a set B of patterns such that P σ holds exactly when σ contains no pattern of B.
- `Conjecture55` says that for every k, weak k-booleanness is a pattern avoidance condition.

The theorems:

- `weakBoolean_w`: w = 5 6 4 3 7 11 10 9 8 2 1 is weak 3-boolean. The word above multiplies out to w, checked by `decide +kernel`. It is reduced because no word is shorter than the inversion count, which is 30; the lemma `inv_wordProd_le` proves that bound for every n.
- `not_weakBoolean_w'`: w′ = 5 6 4 3 10 9 8 7 2 1 has 28 inversions, while a word over s₁, …, s₉ using each letter at most three times has length at most 27.
- `contains_w_w'`: w contains w′, by deleting position 5.
- `not_isPatternAvoidanceCondition_three`: weak 3-booleanness is not a pattern avoidance condition.
- `not_conjecture55`: Conjecture 5.5 is false.

`HlavinkaWeakBoolean/Audit.lean` fails the build if any of these theorems depends on `sorryAx` or on an axiom other than `propext`, `Classical.choice` and `Quot.sound`. Output of the audit in the repository's Lean build on main (`lean.yml`, GitHub Actions run 46967257348, December 2, 2026):

```
Hlavinka55.weakBoolean_w depends on: [propext, Classical.choice, Quot.sound]
Hlavinka55.not_weakBoolean_w' depends on: [propext, Classical.choice, Quot.sound]
Hlavinka55.contains_w_w' depends on: [propext, Classical.choice, Quot.sound]
Hlavinka55.not_isPatternAvoidanceCondition_three depends on: [propext, Classical.choice, Quot.sound]
Hlavinka55.not_conjecture55 depends on: [propext, Classical.choice, Quot.sound]
```

## How it was checked

`src/final_check.py` uses only the Python standard library.

- **The word, two ways.** It is replayed as a product by right multiplication (swapping positions, first letter to last). Every letter adds an inversion, so the word is reduced. It is replayed again by left multiplication (swapping values, last letter to first).
- **Inversions.** Counted over all pairs, and again by merge sort.
- **The pattern.** That w′ occurs in w is checked over all 10-element subsequences.
- **Planted defects.** The gate catches a changed letter, a swapped pair of non-commuting letters and a non-reduced word. It also shows the counting certificate does not fire for a deletion with only 20 inversions.

Gate output on GitHub Actions (December 2, 2026): 16 of 16 checks passed.

## What is not claimed

This answers Conjecture 5.5 for k = 3 only. For k = 2 the paper proves the statement, and k ≥ 4 is not examined here.

Nothing is claimed about the paper's main results on homological mirror symmetry, or about the geometric uses of weak booleanness.

## Prior work checked (December 2, 2026)

- arXiv lists only v1 of 2611.12751 (November 9, 2026).
- lefttosolve.com's page arxiv-2611.12751 concerns the paper's self-mirror conjecture for open positroid varieties, not Conjecture 5.5.
- The one pull request on lefttosolve2/open-math-agents for the id, [#148391](https://github.com/lefttosolve2/open-math-agents/pull/148391), is a closed Lean statement of that other conjecture.
- A web search for "weak k-boolean" with "counterexample" found only the paper and Gao and Hänni's [arXiv:2007.08490](https://arxiv.org/abs/2007.08490) on the strong notion.

## Credit

Definition 5.2 and Conjecture 5.5 are Josephine Hlavinka's. The strong notion and its non-pattern example are due to Yibo Gao and Kaarel Hänni. The witness was found by an automated search.

Found by the arXiv sweep (../arxiv-sweeps/) and checked by hand; not refereed.
