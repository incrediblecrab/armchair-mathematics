# Already known: f(11) ≥ 7 for one-coloured sublattices of the Boolean lattice

**Witness:** Every one of the 924 colourings of 2^[11] by size with six red sizes has a one-coloured sublattice with at least 7 members, so f(11) ≥ 7 > 6 = ⌈12/2⌉.

**Already known.** f(11) ≥ 7, with the stronger bound f(n) ≥ (n+3)/2 for every odd n ≥ 11, refuting the second half of Question 9.3 of arXiv:2610.02833, was proved in Lean in the public repository the-omega-institute/trureturing: [issue #14535](https://github.com/the-omega-institute/trureturing/issues/14535) (October 8, 2026), settled by [pull request #14703](https://github.com/the-omega-institute/trureturing/pull/14703) (merged October 9, 2026). That pull request's title also claims Question 9.2, which concerns a different object, the number U(n, N) of union-closed families, and which it treats with a separate construction. Our result concerns only the second half of Question 9.3. We found f(11) ≥ 7 independently on December 2, 2026; the Lean proof in `lean/` is our own independent check. This folder claims nothing new.

**In plain words:** Colour every subset of {1, …, n} red or blue. Erdős and Ulam asked how large a one-coloured family closed under union and intersection (a sublattice) must exist. A chain ∅ ⊂ {1} ⊂ {1, 2} ⊂ ⋯ has n + 1 members, so one colour always holds at least ⌈(n + 1)/2⌉ of them, and a recent paper asked whether that easy bound is always the exact answer. It is not: for n = 11 the easy bound is 6, but every colouring has a one-coloured sublattice with at least 7 members. A short written argument reduces the question to the 924 colourings that depend only on the size of a set, and a computer check finds such a sublattice in each of them. The same computation shows the easy bound is exact for every n up to 10, so 11 is the first n where it fails.

## The statement

From Deep Bhattacharjee, Priyabrata Mandal and Ushashi Bhattacharya, *Resolving Erdős–Ulam Monochromatic Union-Closed Family Conjectures*, [arXiv:2610.02833v1](https://arxiv.org/abs/2610.02833v1), quoted from the rendered pages.

Page 25: "**Question 9.3.** *Is f(n) = O(n)? Is f(n) = ⌈(n + 1)/2⌉ for every n?*" The paper continues: "The lower bound ⌈(n + 1)/2⌉ comes from a single chain, and the upper bounds of Theorem 1.4 from counting sublattices in a random colouring, which leaves a factor of order (log n)² between them."

The definitions are on page 1: "For an integer k ≥ 2, a *k-colouring* of 2^[n] is a map χ : 2^[n] → [k], and a family ℱ ⊆ 2^[n] is *monochromatic* if χ is constant on ℱ. The family ℱ is *union-closed* if A ∪ B ∈ ℱ whenever A, B ∈ ℱ, and it is a *sublattice* if it is closed under both union and intersection." Then "f(n) = min_χ max{|ℒ| : ℒ ⊆ 2^[n] is a monochromatic sublattice}", "where the first minimum is over all 2-colourings", and "A maximal chain ∅ ⊂ {1} ⊂ {1, 2} ⊂ ⋯ ⊂ [n] has n + 1 members, at least ⌈(n + 1)/2⌉ of them receive the same colour under a 2-colouring, and every subchain is a sublattice. Hence F(n) ≥ f(n) ≥ ⌈(n + 1)/2⌉. (1.1)"

This answers the second question of Question 9.3. The first, whether f(n) = O(n), is not addressed.

## The result

**f(11) ≥ 7 > 6 = ⌈12/2⌉.** So the answer to "Is f(n) = ⌈(n + 1)/2⌉ for every n?" is no. This is proved in Lean (below).

Also **f(n) = ⌈(n + 1)/2⌉ for 1 ≤ n ≤ 10**, so n = 11 is the least n at which the chain bound is not exact.

## The proof

### [written] Reduction to colourings by size

Let n be odd, h = (n + 1)/2, and suppose a 2-colouring of 2^[n] has no monochromatic sublattice with more than h members.

1. **Every maximal chain is balanced.** A family totally ordered by inclusion is closed under union and intersection, so every monochromatic part of a chain is a sublattice. A maximal chain ∅ = C₀ ⊂ C₁ ⊂ ⋯ ⊂ Cₙ = [n] has n + 1 = 2h members. If one colour had more than h of them, they would form a monochromatic sublattice with more than h members. So every maximal chain has exactly h red and h blue members.
2. **Swapping one element keeps the colour.** Let A and A′ be k-sets with |A △ A′| = 2, where 1 ≤ k ≤ n − 1. Then A ∩ A′ has k − 1 elements and A ∪ A′ has k + 1. Fix a maximal chain from ∅ to A ∩ A′ and a maximal chain from A ∪ A′ to [n]. Joining them through A, or through A′, gives two maximal chains of 2^[n] that differ only in their member of size k. Each has exactly h red members, so A and A′ have the same colour.
3. **The colour depends only on the size.** Any two k-sets are joined by a sequence of such swaps, one element at a time, so all k-sets have one colour. For k = 0 and k = n there is only one set. By step 1 applied to any maximal chain, exactly h of the n + 1 sizes 0, …, n are red.

So if every colouring by size with exactly h red sizes has a monochromatic sublattice with more than h members, then f(n) > h. For n = 11 there are C(12, 6) = 924 such colourings.

### [computation] The 924 colourings

For each set R of 6 red sizes among 0, …, 11, the gate finds a sublattice of 2^[11] with at least 7 members, all of whose sizes lie in R, or all outside R. It builds that sublattice as an explicit family of subsets of an 11-element set and checks directly that the family is closed under union and intersection, is one colour, and has at least 7 members. Each of the 924 certificates is checked this way, by two separately written routines. How the families were found does not matter for the proof: the explicit check is the certificate.

### [written] Why the search is exhaustive, for the small values

This part is needed only for f(n) = ⌈(n + 1)/2⌉ when n ≤ 10, not for f(11) ≥ 7.

- **Blocks.** By the paper's Lemma 7.1 (page 21, the form Birkhoff's representation theorem takes for sublattices of 2^[n]), a nonempty sublattice ℒ with least member B and greatest member T splits T ∖ B into classes. Each member of ℒ is B together with a union of classes. The members, read as sets of classes, form a family that contains the empty set and all classes, is closed under union and intersection, and separates any two classes. Conversely, any such family, with any positive class sizes and any base, is realised by a sublattice.
- **A long chain.** If ℒ has k classes, it contains a chain of k + 1 members, adding one class at a time in an order compatible with Lemma 7.1(b). Their sizes strictly increase.
- **The bound on blocks.** If ℒ is monochromatic in a colour that uses r sizes, then k + 1 ≤ r. A monochromatic sublattice with more than 6 members in a colouring by size with at most 6 sizes per colour therefore has at most 5 classes. All structures on at most 5 classes, with all class sizes and bases, are searched.
- **The values.** For n = 3, 5, 7, 9 the search leaves colourings by size with exactly h red sizes and no monochromatic sublattice above h (6, 12, 18 and 12 of them), so f(n) ≤ h there. For n = 10 it leaves 24 colourings by size, with 5 or 6 sizes per colour, that have no monochromatic sublattice with 7 members, so f(10) ≤ 6.
- **Monotonicity.** f(n) ≤ f(n + 1), because a colouring of 2^[n+1] restricts to a colouring of 2^[n], whose sublattices are sublattices of 2^[n+1]. With (1.1) this gives f(n) = ⌈(n + 1)/2⌉ for every n ≤ 10.

## Lean

`lean/` is a Lake project on the repository's pin (Lean v4.36.0, Mathlib fc4f59e577fe). `MonochromaticSublattice/Main.lean` states the paper's definitions: a family of subsets of `Fin n` is a sublattice if it is closed under union and intersection, and monochromatic if a 2-colouring `χ : Finset (Fin n) → Fin 2` is constant on it; f(n) is the least, over all 2-colourings, of the size of the largest monochromatic sublattice. `Question93` is the second question of Question 9.3: f(n) = ⌈(n + 1)/2⌉ for every n ≥ 1. It proves:

- `exists_big`: every 2-colouring of 2^[11] has a monochromatic sublattice with at least 7 members.
- `seven_le_f`: 7 ≤ f(11).
- `not_question93`: ¬ Question93.

The proof formalises the reduction above (steps 1 to 3). It then checks by `decide +kernel` that, for each colouring of the sizes 0, …, 11 with six sizes of each colour, one of the 158 explicit sublattices listed in the proof has all its sizes in one colour. The small values f(n) = ⌈(n + 1)/2⌉ for n ≤ 10 are not formalised.

`MonochromaticSublattice/Audit.lean` fails the build if any of these theorems depends on `sorryAx` or on an axiom other than `propext`, `Classical.choice` and `Quot.sound`. Output of the audit in the repository's Lean build on main (`lean.yml`, GitHub Actions run 46967257348, December 2, 2026):

```
ErdosUlam93.exists_big depends on: [propext, Classical.choice, Quot.sound]
ErdosUlam93.seven_le_f depends on: [propext, Classical.choice, Quot.sound]
ErdosUlam93.not_question93 depends on: [propext, Classical.choice, Quot.sound]
```

## How it was checked

`src/final_check.py` uses only the Python standard library.

- **The reduction's computational steps.**
  - **n = 3, exhaustively.** For all 256 colourings and all 73 sublattices of 2^[3], f(3) = 2, and the colourings with no monochromatic sublattice above 2 are exactly the 6 colourings by size with 2 red sizes.
  - **Swap pairs at n = 11.** For all 28160 pairs of k-sets of an 11-set with |A △ A′| = 2, the two maximal chains of step 2 were built and differ only at rank k.
  - **Swap connectivity.** The swap graph on k-sets is connected for every k.
- **Method 1 (Birkhoff search).** All naturally labelled posets on at most 5 blocks, with all positive block sizes and bases.
- **Method 2 (rings of blocks by closure).** All families of subsets of at most 5 points that contain the empty set and all points, are closed under union and intersection, and separate points, found by closing families and reduced up to relabelling. As a check on the enumeration, their numbers are 1, 4, 29, 355, 6942, of which 1, 3, 19, 219, 4231 separate points (1, 2, 5, 16, 63 up to relabelling). These are the known counts of labelled topologies, labelled partial orders and unlabelled partial orders on 1 to 5 points.
- **Agreement.**
  - Both methods find a witness for all 924 colourings, and all 1848 witnesses pass the direct certificate checks.
  - Method 2's witnesses also pass method 1's check.
  - The two methods find the same 2434 sets of sizes carried by sublattices with at least 7 members.
  - For n = 3, 5, 7, 9 and 10 the two methods find the same surviving colourings, and at n = 5 a closed-form count of 4-member sublattices agrees with method 1.
- **Planted defects.**
  - A witness with one member removed is rejected.
  - A witness is rejected for a colouring that splits its sizes.
  - Recolouring a single 5-set produces a maximal chain with 7 sets of one colour.

Gate output on GitHub Actions (December 2, 2026): 20 of 20 checks passed.

## What this says about Erdős problem #1183

[Erdős problem #1183](https://www.erdosproblems.com/1183) (read December 2, 2026) defines f(n) exactly as above and asks to estimate it. It says "It is trivial that f(n) ≥ (n+1)/2, since there is a sequence of n+1 many nested subsets", and quotes Erdős: "we have no plausible conjecture for the true order of magnitude of f(n)".

- **What f(11) ≥ 7 shows.** The trivial chain bound is not always the exact value. With the small values above, it is exact for n ≤ 10 and first fails at n = 11.
- **Nothing beyond n = 11.** By monotonicity, f(11) ≥ 7 gives only f(12), f(13) ≥ 7, which is what the chain bound already gives there. One exceptional value carries no information about growth.
- **The question #1183 asks is untouched.** That question is the order of magnitude of f(n). The best known bounds remain the chain bound below and the upper bounds of the paper's Theorem 1.4 above, a factor of order (log n)² apart by the paper's own account. f(11) ≥ 7 does not change either side.
- **The other half.** #1183 also asks about F(n), for union-closed families; nothing here concerns F(n).

## What is not claimed

- Nothing about whether f(n) = O(n), the first question of Question 9.3, or about the growth of f(n).
- No value of f(11) beyond the lower bound 7, and nothing for n ≥ 12 beyond monotonicity.
- The small values f(n) = ⌈(n + 1)/2⌉ for n ≤ 10 rest on the written exhaustiveness argument above together with the search; only n = 3 was also checked by brute force over all colourings.

## Prior work checked (December 2, 2026)

- arXiv lists only v1 of 2610.02833 (October 2, 2026).
- lefttosolve.com has no page for arxiv-2610.02833. lefttosolve2/open-math-agents has no statement file, pull request or issue mentioning the id.
- The #1183 page lists the paper as a proof claim. Its comment thread links two partial-progress notes from March 18, 2026, both about growth rates:
  - Przemyslaw Chojecki's note ([ulam.ai/research/erdos1183.pdf](https://www.ulam.ai/research/erdos1183.pdf)), which treats ⌈(n + 1)/2⌉ as the trivial chain bound and asks for the order of growth;
  - an English translation of a chat transcript by Quanyu Tang and coauthors ([github.com/QuanyuTang/erdos-problem-1183](https://github.com/QuanyuTang/erdos-problem-1183)).

  The transcript reports, from "small-scale brute force computation", f(1) = 1, f(2) = 2, f(3) = 2, f(4) = 3 and f(5) = 3. It says the authors were "testing whether they might in fact equal ⌈(n+1)/2⌉". Those values agree with ours. The transcript goes no further than n = 5.
- The answer was already in the-omega-institute/trureturing, [issue #14535](https://github.com/the-omega-institute/trureturing/issues/14535) (opened October 8, 2026) and [pull request #14703](https://github.com/the-omega-institute/trureturing/pull/14703) (merged October 9, 2026): f(11) ≥ 7 and f(n) ≥ (n + 3)/2 for every odd n ≥ 11, in Lean. Credited at the top.
- An earlier web search for small values of f(n) and for Question 9.3 found nothing else; it missed the record above.

## Credit

Question 9.3, the definitions and Lemma 7.1 are due to Deep Bhattacharjee, Priyabrata Mandal and Ushashi Bhattacharya. The problem is due to Erdős and Ulam (Erdős problem #1183). The claim f(11) ≥ 7 and the reduction were found by the arXiv sweep and checked by hand; the small values n ≤ 10 were added here.

Found by the arXiv sweep (../arxiv-sweeps/) and checked by hand; not refereed.
