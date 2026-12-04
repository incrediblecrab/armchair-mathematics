# Weak k-booleanness is not a pattern avoidance condition for any k ≥ 3

**Witness:** w = 5 6 4 3 7 11 10 9 8 2 1 is weak 3-boolean; its pattern w′ = 5 6 4 3 10 9 8 7 2 1 (delete the entry 7) is not, since inv(w′) = 28 > 27 = 3 × 9. **For every k ≥ 3:** w_k = (4k−1, 4k−2, 2k−2, 2k−3, …, 3, 1, 2, 2k−1, 4k−3, 4k−4, …, 2k) ∈ S_{4k−1} is weak k-boolean; deleting the entry 2k − 1 leaves a pattern with 4k² − 2k − 2 > k(4k − 3) inversions, so it is not.

**In plain words:** A permutation can be built by repeatedly swapping neighbouring entries. A recent paper calls it "weak k-boolean" if some shortest way of building it uses each kind of swap at most k times, and guesses that this property can be described by a list of forbidden patterns. Any property of that kind is inherited by every pattern inside a permutation. We found a permutation of 11 entries that is weak 3-boolean, but removing a single entry leaves one that is not. The same construction works for every k ≥ 3, with 4k − 1 entries. So the guess is false for every k ≥ 3. For k = 1 and k = 2 it is known to be true.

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

## Every k ≥ 3

Put n = 4k − 1. Let L = s_2 s_4 ⋯ s_{2k−2} s_1 s_3 ⋯ s_{2k−1} and R = s_{2k+1} s_{2k+3} ⋯ s_{4k−3} s_{2k+2} s_{2k+4} ⋯ s_{4k−2} s_{2k} be the bipartite Coxeter words on s_1, …, s_{2k−1} and on s_{2k}, …, s_{4k−2}, and write B⁻ for B without its last letter. The word

R^{k−1} R⁻ s_{2k−1} s_{2k} L^{k−1} L⁻

has length 4k² − 2k = k(n − 1) and uses each of s_1, …, s_{4k−2} exactly k times. Read as swaps of positions, first letter first (as for the word above), its product is

**w_k = (4k−1, 4k−2, 2k−2, 2k−3, …, 3, 1, 2, 2k−1, 4k−3, 4k−4, …, 2k) ∈ S_{4k−1}.**

- **The product.** L permutes positions 1, …, 2k as a single 2k-cycle (odd positions step one way, even positions the other), so L^k reverses those positions. Likewise R^k reverses positions 2k, …, 4k − 1. Since R = R⁻ s_{2k} and L = L⁻ s_{2k−1}, the word has the same product as R^k s_{2k} s_{2k−1} s_{2k} L^k s_{2k−1}, and following each position through gives w_k.
- **The pattern.** The entry 2k − 1 (at position 2k + 1) is inverted only with 4k − 1 and 4k − 2. Deleting it gives w′_k = (4k−2, 4k−3, 2k−2, …, 3, 1, 2, 4k−4, …, 2k−1) ∈ S_{4k−2}. The non-inverted pairs of positions i < j of w′_k are the (2k − 2)² pairs with 3 ≤ i ≤ 2k < j and the pair (2k − 1, 2k), so inv(w′_k) = C(4k−2, 2) − (2k − 2)² − 1 = 4k² − 2k − 2.
- **w_k is weak k-boolean.** inv(w_k) = inv(w′_k) + 2 = 4k² − 2k, the length of the word, so the word is reduced. (Lean proves the two inversion counts as lower bounds, which is all either step needs; the equalities are the count above.)
- **w′_k is not.** A word over s_1, …, s_{4k−3} that uses each letter at most k times has at most k(4k − 3) = 4k² − 3k letters, fewer than 4k² − 2k − 2 exactly when k ≥ 3.

So for every k ≥ 3, weak k-booleanness is not closed under taking patterns and is not a pattern avoidance condition. For k = 2 the deletion has 2(n − 2) inversions, which is consistent with Lemma 5.4. The paper also reports computational evidence, communicated by Yibo Gao, that weak 3-booleanness is likely a pattern avoidance condition (page 49); the k = 3 witness shows that it is not.

The k = 3 member, 11 10 4 3 1 2 5 9 8 7 6, is the inverse of the witness w above. Taking inverses reverses reduced words and preserves both weak k-booleanness and pattern containment, so the family is the k = 3 witness carried to every k. The k = 4 member, 15 14 6 5 4 3 1 2 7 13 12 11 10 9 8, and the family for every k ≥ 3 were proposed by a later automated run, with a sketch of the proof, and checked by hand. A computation on GitHub Actions during that check confirmed, for every k = 2, …, 40, the product, the reducedness, the letter counts, the two inversions of the entry 2k − 1 and the count after deleting it; that script is not part of this folder's gate.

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

### Every k ≥ 3

`HlavinkaWeakBoolean/Family.lean` proves the family for every k, using the definitions of `Main.lean` unchanged. Nothing in it is checked for particular values of k only.

- `kword k` is the word R^{k−1} R⁻ s_{2k−1} s_{2k} L^{k−1} L⁻, built from lists of letters (`kword_three` spells it out for k = 3). `kword_count_eq`: each of s_1, …, s_{4k−2} occurs exactly k times.
- `natProd` multiplies a word out as a function on ℕ, and `wordProd_val` says it agrees with `wordProd` on `Fin n`. `natProd_Lw` and `natProd_Rw` show that L and R act on their blocks as a rotation `rot`; `rot_iterate` and `rot_self` show that the k-th power reverses the block.
- `wk_apply`: the product `wk k` of the word is w_k, in one-line notation (`W k`, 0-indexed), for every k ≥ 2.
- `wp k` is w′_k (`wp_apply`), and `contains_wk_wp`: w_k contains w′_k, by deleting position 2k + 1.
- `inv_wp`: inv(w′_k) ≥ 4k² − 2k − 2, by bounding the non-inverted pairs. `inv_wk`: inv(w_k) ≥ inv(w′_k) + 2, from the two inversions of the deleted entry.
- `weakBoolean_wk`: w_k is weak k-boolean for every k ≥ 2. The word has at most k(4k − 2) letters, and no word with product w_k is shorter than inv(w_k) ≥ 4k² − 2k (`inv_wordProd_le`).
- `not_weakBoolean_wp`: w′_k is not weak k-boolean for k ≥ 3.
- `not_isPatternAvoidanceCondition` (also stated as `not_conjecture55_forall`): for every k ≥ 3, weak k-booleanness is not a pattern avoidance condition.

The proofs were drafted with GPT-6.2 Astra (OpenAI) and Claude Opus 5.5 (Anthropic). `Audit.lean` checks these theorems too. Output of the audit for the whole package, from a GitHub Actions run of `lean-sandbox.yml` (run 47176080211, December 3, 2026, Lean v4.36.0) on a single file that concatenates `Main.lean`, `Family.lean` and `Audit.lean` in import order:

```
Hlavinka55.weakBoolean_w depends on: [propext, Classical.choice, Quot.sound]
Hlavinka55.not_weakBoolean_w' depends on: [propext, Classical.choice, Quot.sound]
Hlavinka55.contains_w_w' depends on: [propext, Classical.choice, Quot.sound]
Hlavinka55.not_isPatternAvoidanceCondition_three depends on: [propext, Classical.choice, Quot.sound]
Hlavinka55.not_conjecture55 depends on: [propext, Classical.choice, Quot.sound]
Hlavinka55.wk_apply depends on: [propext, Classical.choice, Quot.sound]
Hlavinka55.wp_apply depends on: [propext, Classical.choice, Quot.sound]
Hlavinka55.contains_wk_wp depends on: [propext, Classical.choice, Quot.sound]
Hlavinka55.weakBoolean_wk depends on: [propext, Classical.choice, Quot.sound]
Hlavinka55.not_weakBoolean_wp depends on: [propext, Classical.choice, Quot.sound]
Hlavinka55.not_isPatternAvoidanceCondition depends on: [propext, Classical.choice, Quot.sound]
Hlavinka55.not_conjecture55_forall depends on: [propext, Classical.choice, Quot.sound]
```

## How it was checked

`src/final_check.py` uses only the Python standard library.

- **The word, two ways.** It is replayed as a product by right multiplication (swapping positions, first letter to last). Every letter adds an inversion, so the word is reduced. It is replayed again by left multiplication (swapping values, last letter to first).
- **Inversions.** Counted over all pairs, and again by merge sort.
- **The pattern.** That w′ occurs in w is checked over all 10-element subsequences.
- **Planted defects.** The gate catches a changed letter, a swapped pair of non-commuting letters and a non-reduced word. It also shows the counting certificate does not fire for a deletion with only 20 inversions.

Gate output on GitHub Actions (December 2, 2026): 16 of 16 checks passed.

## What is not claimed

This answers Conjecture 5.5 for every k ≥ 3, read as a statement about each k. For k = 1 and k = 2 the statement is true (the paper proves k = 2), and nothing here bears on them. The gate in `src/final_check.py` checks only the k = 3 witness; the family is checked by the Lean proof.

Nothing is claimed about the paper's main results on homological mirror symmetry, or about the geometric uses of weak booleanness.

## Prior work checked (December 2, 2026)

- arXiv lists only v1 of 2611.12751 (November 9, 2026).
- lefttosolve.com's page arxiv-2611.12751 concerns the paper's self-mirror conjecture for open positroid varieties, not Conjecture 5.5.
- The one pull request on lefttosolve2/open-math-agents for the id, [#148391](https://github.com/lefttosolve2/open-math-agents/pull/148391), is a closed Lean statement of that other conjecture.
- A web search for "weak k-boolean" with "counterexample" found only the paper and Gao and Hänni's [arXiv:2007.08490](https://arxiv.org/abs/2007.08490) on the strong notion.

Checked again for the family (December 3, 2026):

- The published version of Gao and Hänni (*Boolean elements in the Bruhat order*, Combinatorial Theory 5(3) (2025) #13, page 18, rendered) asks: "Question 4.5. Is there another notion of k-boolean permutations that can be characterized by pattern avoidance, for general k?" The family shows that Hlavinka's weak notion is not such a notion for any k ≥ 3. The arXiv version, which has only v1, has no Question 4.5.
- The hand check reports that Bridget Tenner's [arXiv:1106.2839](https://arxiv.org/abs/1106.2839) and [arXiv:2002.10503](https://arxiv.org/abs/2002.10503) study repeated letters in reduced words one letter at a time, not a cap on all letters at once.
- The hand check also reports that OpenAlex lists no works citing arXiv:2611.12751, and that a GitHub issue search for "weak k-boolean", "weak 4-boolean" and "Hlavinka Conjecture 5.5" found nothing but this folder.

Checked again December 3, 2026 (citers and the literature on repeated letters):

- **The published Gao and Hänni, read in full.**
  - Definition 4.1 is the strong notion: "A permutation w ∈ Sn is k-boolean if for any reduced word of w, there is no simple transposition si that appears strictly more than k times."
  - Remark 4.3 gives the non-pattern example 436512 in 4357612 for that strong notion. It points to an algorithm "of finding reduced words where a certain s_i appears minimally".
  - Question 4.5 is quoted above.
  - Nothing in it concerns the "some reduced word" notion.
- **Gaetz, Gao, Jiradilok, Nenashev and Postnikov.** Their *Repeatable patterns and the maximum multiplicity of a generator in a reduced word* ([arXiv:2204.03033](https://arxiv.org/abs/2204.03033)) is the reference of that remark. Its Proposition 5.1 computes the least number of copies of one generator s_i over all reduced words of w. It concerns one letter at a time, not all letters at once, and says nothing about patterns.
- **Citers.**
  - Gao and Hänni: 8 citing works (Semantic Scholar lists 6, OpenAlex 8, and the union is 8). Every one we could obtain was grepped in full text; they use ordinary (1-)boolean elements or the strong notion only.
  - Hlavinka (arXiv:2611.12751): Semantic Scholar and OpenAlex list no citers, and arXiv still lists only v1.
  - Google Scholar (December 3, 2026) lists one work citing Hlavinka's paper: Mingyuan Hu and Vivek Shende, *On sinks and mirrors* ([arXiv:2611.11660](https://arxiv.org/abs/2611.11660), November 8, 2026), on homological mirror symmetry for sink-recurrent cluster varieties. It mentions Hlavinka's paper, as forthcoming, in its acknowledgements. Its full text contains neither "boolean" nor "pattern avoidance" nor "reduced word".
- **Jin and Zhao.** Yindong Jin and Qian Zhao, *Completing the reduced word criterion in finite Weyl types* (Bulletin of the Australian Mathematical Society, 2026, [doi:10.1017/S0004972726102093](https://doi.org/10.1017/S0004972726102093)), cites Gao and Hänni. We read only its abstract and reference list: the full text could not be downloaded and there is no arXiv version. It concerns the reduced-word criterion for Levi-spherical Schubert varieties in types B and C.
- **Hodges and Yong.** That criterion is Reuven Hodges and Alexander Yong's, *Coxeter combinatorics and spherical Schubert geometry* (Journal of Lie Theory 32 (2022), [arXiv:2007.09238](https://arxiv.org/abs/2007.09238)). Its Definition 3.1 (page 13, rendered) calls w ∈ S_n I-spherical, for a set I of left descents of w, if some reduced word uses each s_d with d ∉ I at most once and, between any two consecutive members a < b of {0, n} ∪ ({1, …, n − 1} ∖ I), has fewer than C(b − a + 1, 2) letters s_i with a < i < b. Like weak k-booleanness this asks for some reduced word, but it caps the letters of each block of I in total, not each letter by a common k, and I depends on w. Their Conjecture 3.9 (page 14), that the maximal case, I the set J(w) of all left descents of w, is a pattern avoidance condition, was proved by Christian Gaetz, *Spherical Schubert varieties and pattern avoidance* ([arXiv:2104.03264](https://arxiv.org/abs/2104.03264); abstract, rendered). That result is about a different property and says nothing about weak k-booleanness.
- **Daly.** Daniel Daly's thesis (*Permutation Patterns, Reduced Decompositions with Few Repetitions and the Bruhat Order*, University of Denver, 2009) and his preprint *Fibonacci numbers, reduced decompositions and 321/3412 pattern classes* were grepped in full. Both treat reduced words with one or two repeated letters in total, not a bound on every letter. His 2013 paper in Graphs and Combinatorics is behind a paywall and was not read.
- **Tenner and Tenner–Vatter.**
  - Tenner's *The range of repetition in reduced decompositions* ([arXiv:2002.10503](https://arxiv.org/abs/2002.10503)) was re-read: its Theorem 2.2 again treats one letter at a time.
  - Tenner and Vatter's *Cyclomatic numbers and permutations* ([arXiv:2607.06198](https://arxiv.org/abs/2607.06198)) counts the total number of repeated letters, which is the same in every reduced word.
  - Tenner's *Reduced word manipulation* ([arXiv:1503.05205](https://arxiv.org/abs/1503.05205)) and about twenty works citing Tenner's or Daly's papers were grepped in full for "boolean", "at most k times", "each letter" and "multiplicity", with no relevant hit.
- **Citers from Google Scholar (December 3, 2026).** Google Scholar's citer lists, read on December 3, 2026, gave the five works below. Some may be among the Gao–Hänni citers grepped earlier, but none was named there. Each was grepped in full text for "k times", "at most k", "k-boolean", "reduced word" with "each", "pattern avoidance", "twice" and "repeated", and every hit was read in context; the Levens–Lewis–Tenner pages quoted were read rendered. None treats a cap on every letter in some reduced word for k ≥ 3.
  - **Owen John Levens, Joel Brewster Lewis and Bridget Eileen Tenner,** *Global patterns in signed permutations* ([arXiv:2504.13108](https://arxiv.org/abs/2504.13108)). Its open questions (pages 19–20) concern Gao and Hänni's 2-boolean elements, "those elements whose reduced decompositions contain each generator at most twice", which in the symmetric group avoid "3421, 4312, 4321, and 456123", and ask whether this property is persistent, that is, characterised among the signed permutations of type B by global avoidance of the same patterns. That is k = 2 and the strong notion.
  - **Tenner,** *Prism permutations in the Bruhat order* ([arXiv:2307.04631v2](https://arxiv.org/abs/2307.04631v2)). Theorem 1.5 (pages 2–3) is the case k = 1, where "every" and "some" reduced word without repeated letters agree. A prism has a reduced word in which a single letter appears once, not between two copies of a neighbour (Theorem 2.11), and prisms are characterised by containing one of eight calibrated patterns (Theorem 3.7). That is a condition on one letter, not a cap on all.
  - **Tenner,** *Interval structures in the Bruhat and weak orders* ([arXiv:2001.05011v3](https://arxiv.org/abs/2001.05011v3)). Its arguments with repeated letters (Theorem 5.1, Lemma 5.4) concern one letter at a time, in intervals above an atom.
  - **Christian Gaetz and Yibo Gao,** *Billey–Postnikov posets, rationally smooth Schubert varieties, and Poincaré duality* ([arXiv:2512.08168](https://arxiv.org/abs/2512.08168)), cites Gao and Hänni only for a lemma on inversion sets. **Yibo Gao and Hai Zhu,** *Boolean Schubert structure coefficients* ([arXiv:2405.05527](https://arxiv.org/abs/2405.05527)), cites them only for ordinary boolean elements, products of distinct simple reflections.
- **DataCite and GitHub (December 3, 2026).**
  - DataCite, which registers Zenodo and arXiv DOIs among others, was queried for "weak k-boolean" and its variants, "2611.12751", Hlavinka (79 records: Josephine Hlavinka's four arXiv preprints, the rest unrelated), "pattern avoidance condition", the witness in one-line notation, and phrases such as "at most twice" or "at most k times" with reduced words. The 636 records of Zenodo and similar repositories created from November 9 to December 3, 2026 that mention Bruhat, Coxeter, Schubert, reduced words, simple or adjacent transpositions, braid words, cluster varieties or positroids were screened by title. None other than Hlavinka's paper itself concerns weak k-booleanness.
  - The nearest record is Zixuan He, *Global pattern bases for signed permutations* (Zenodo, November 30, 2026, [doi:10.5281/zenodo.24668592](https://doi.org/10.5281/zenodo.24668592)), read from its description only. On the two-booleanity question of Levens, Lewis and Tenner (above) it reports that global avoidance of the ordinary list implies signed two-booleanity, where every reduced expression uses each generator at most twice, and that the implication is strict. That is k = 2 and the strong notion.
  - The file listings of eight GitHub repositories of conjecture work and formalisations (1337isnot1337/solved-conjectures, andyst-dev/conjecture-hunting, google-deepmind/formal-conjectures, Javiops/conjeturas-resultados, lefttosolve2/open-math-agents, mxym/math, rainwangphy/aftd-platform, the-omega-institute/trureturing) were matched on file names for "boolean", "Hlavinka" and the arXiv id; GitHub truncated the listing of lefttosolve2/open-math-agents. Judged by file name, the only match about booleanity of permutations is the-omega-institute/trureturing's [TwoBooleanPersistenceRefutation](https://github.com/the-omega-institute/trureturing/blob/dev/Blueprint/D5/S1/Words/TwoBooleanPersistenceRefutation.md) (committed September 7, 2026), read from its blueprint page: the longest signed permutation of type B₂ is 2-boolean in the strong sense, every reduced word using each generator at most twice, but globally contains 4321, against the same question. That is again k = 2 and the strong notion.
- **Gaps.** Google Scholar refused automated access on December 2; its citer lists were read on December 3 (above). Most of the roughly 115 works citing Tenner's papers were screened by title only. Google Scholar's citer list of Gao and Hänni also includes Yibo Gao, Reuven Hodges and Alexander Yong, *Classification of Levi-spherical Schubert varieties* (Selecta Mathematica 29 (2023), Paper No. 55), which we checked only in its arXiv version ([arXiv:2104.10101](https://arxiv.org/abs/2104.10101)): there it cites Gao and Hänni only beside its Proposition 2.7, on products of distinct generators (page 5, rendered). The same list includes Yibo Gao's MIT thesis *Symmetric structures in the weak and strong Bruhat orders* (2022), which was not read: the repository refused the download.

## Credit

Definition 5.2 and Conjecture 5.5 are Josephine Hlavinka's. The strong notion and its non-pattern example are due to Yibo Gao and Kaarel Hänni. The witness was found by an automated search. The family for every k ≥ 3 was proposed by a later automated run and checked by hand. Its Lean proof was drafted with GPT-6.2 Astra (OpenAI) and Claude Opus 5.5 (Anthropic).

Found by the arXiv sweep (../arxiv-sweeps/) and checked by hand; not refereed.
