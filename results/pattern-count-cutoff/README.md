# Already known: five occurrences do not separate pattern-packing enumerations

**Witness:** two patterns of length 13, π₁ = 5 1 10 6 2 11 7 3 12 8 4 13 9 (overlap 10) and π₂ = 1 5 10 13 2 6 9 12 3 7 8 11 4 (overlap 9), agree at 1, 4, 25, 196, 1764 for one to five occurrences, then give 19188 ≠ 17424 at six.

**Already known.** The same counts (agreement through five occurrences, then 19188 against 17424 at six), from a different pair of patterns (length 16, common overlap 13; ours have length 13), were published on November 26, 2026 in the public repository [1337isnot1337/solved-conjectures](https://github.com/1337isnot1337/solved-conjectures/tree/main/results/blitvic-kammoun-steingrimsson-packing-cutoff), as one case of a stronger result: a construction that rules out every absolute cutoff, where this folder rules out only 5. We found the disagreement independently on December 2, 2026; this folder is kept as an independent recomputation and claims nothing new.

**In plain words:** Take a short permutation pattern and lay copies of it along a longer permutation so that consecutive copies overlap in a fixed number of positions; then count the permutations that can be covered this way, for 1, 2, 3, … copies. A recent paper observed that, for all patterns of length up to 12, two such counting sequences that agree for the first five terms never split later, and asked whether five terms always suffice, for patterns of any length. They do not: two patterns of length 13 give the same counts 1, 4, 25, 196, 1764 for one to five copies and then 19188 against 17424 for six. The paper's second, weaker question, whether some small cutoff depending on the pattern length exists, is not touched.

## The statement

From Natasha Blitvić, Mohammed Slim Kammoun and Einar Steingrímsson, *Permutations, Pattern Covers, Posets and Positivity: Part I: Patterns and Posets*, [arXiv:2610.29846v1](https://arxiv.org/abs/2610.29846v1), quoted from the rendered pages.

Page 48, Section 7, item 8: "As mentioned in the footnote to item 7, if two pattern-overlap combinations have different enumeration for 1-7 occurrences, for patterns of length up to 12, then they have different enumeration already for five occurrences. Is it possible that 5 is a cutoff for any pair of patterns, of arbitrary lengths, or that there is at least a small such bound that depends only on pattern length?"

Footnote 2 on the same page: "These results are from running programs to compute the numbers of permutations covered by each pattern for each possible overlap between 1 and K − 2, and up to at least 7 occurrences. In these data, any two pattern-overlap combinations whose enumerations differ for seven occurrences differ already for five occurrences. Overlap K − 1 is ignored, since that implies that a K-pattern π is increasing or decreasing, with exactly one permutation of each length n ≥ K covered by π."

The definitions are as follows.

- Page 7, Definition 2.5: "A *K-pattern* is a consecutive permutation pattern π ∈ 𝒮_K."
- Page 7, Definition 2.6 (Pattern packing): "Fix K ≥ 2, j ≥ 1, π a K-pattern, and 1 ≤ m < K. We say that a permutation σ ∈ 𝒮_n *m-packs j occurrences of π* or that σ *(m, j)-packs* π if n = K + (j − 1)(K − m) and σ contains occurrences of π starting in positions {1, 1 + d, 1 + 2d, …, 1 + (j − 1)d}, where d = K − m. In other words, σ_{1+(i−1)d} ⋯ σ_{K+(i−1)d} ∼ π, where ∼ is order isomorphism and i runs from 1 to j."
- The enumeration of a pattern-overlap combination (π, m) is the sequence of the numbers of such σ for j = 1, 2, 3, …. Pages 7–8 make clear that two combinations may be compared when their lengths or overlaps differ ("Such equinumerations occur both when we fix pattern length and overlap length and for pairs of patterns of different lengths and with different overlaps"), and page 48 lists, for example, 1324 with overlap 2 and 14253 with overlap 3 in one class.

## The witness and certificate

Both patterns have length K = 13:

- π₁ = 5 1 10 6 2 11 7 3 12 8 4 13 9 with overlap m = 10 (so d = 3);
- π₂ = 1 5 10 13 2 6 9 12 3 7 8 11 4 with overlap m = 9 (so d = 4).

Both overlaps lie in the paper's range 1 to K − 2, and for each pattern the first m and the last m entries are in the same relative order, so consecutive copies fit together.

| occurrences j | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 |
|---|---|---|---|---|---|---|---|---|---|
| π₁, overlap 10 | 1 | 4 | 25 | 196 | 1764 | **19188** | 242829 | 3444967 | 53294948 |
| π₂, overlap 9 | 1 | 4 | 25 | 196 | 1764 | **17424** | 184041 | 2044900 | 23639044 |

The two sequences agree for one to five occurrences and differ at six and at seven. So 5 is not a cutoff for pairs of patterns of arbitrary length, and the extrapolation of footnote 2's observation to length 13 fails. At j = 6 the permutations counted have length 28 (π₁) and 33 (π₂). In the computed range the second sequence is the square of the Catalan numbers (C_j² for j ≤ 9); this is an observation, not a claim.

## How it was checked

`src/final_check.py` uses only the Python standard library. Each count is the number of linear extensions of the order that the windows impose on the positions of σ, counted two ways.

- **Method 1.** Every pair of positions inside each window is compared, and linear extensions are counted bottom-up by dynamic programming over down-sets.
- **Method 2.** Only the relation between consecutive values inside each window is used, and linear extensions are counted top-down by a memoised recursion that removes a maximal element of the remaining down-set.
- **Definition 2.6 read literally.** Both methods agree with a brute force over all permutations on nine small cases (up to length 9), and the example of Remark 2.7 (192837465 1-packs two occurrences of 15243) is reproduced.
- **Anchors from page 48.** Both methods give the Catalan numbers 1, 2, 5, 14, 42, 132, 429 for all seven combinations the paper lists in the Catalan class (1324-2, 14253-3, 136245-3, 142536-4, 1376245-3, 369247815-5, 162738495-7). They also give one sequence for j ≤ 7 for the triple the paper names on the same page as a nontrivial Wilf class: 125634 and 163425 with overlap 2 and 167359248 with overlap 3.
- **Planted defects.**
  - Swapping two entries of π₁ changes the count.
  - Changing π₁'s overlap changes the sequence.
  - The brute force rejects a permutation whose second window has the wrong shape.

Gate output on GitHub Actions (December 2, 2026): 16 of 16 checks passed.

## What is not claimed

- This answers only the first half of item 8: 5 is not a cutoff for patterns of arbitrary length.
- The second half asks whether there is a small bound depending only on the pattern length. Nothing is said about it; for length 13 the pair above shows only that such a bound would have to be at least 6.
- The pair has length 13, just beyond the paper's computations for K ≤ 12. It does not contradict the paper's data.
- No search was made for the least length at which a split after five agreeing terms occurs, or for pairs of the same overlap.

## Prior work checked (December 2, 2026)

- arXiv lists only v1 of 2610.29846 (October 21, 2026).
- The lefttosolve.com page for arxiv-2610.29846 formalizes a maximal-packing statement (`packingCount pattern overlap copies ≤ packingCount optimal overlap copies`), not item 8.
- On lefttosolve2/open-math-agents, the id appears in pull requests [#57590](https://github.com/lefttosolve2/open-math-agents/pull/57590), [#62990](https://github.com/lefttosolve2/open-math-agents/pull/62990) and [#140758](https://github.com/lefttosolve2/open-math-agents/pull/140758) and in issues [#110851](https://github.com/lefttosolve2/open-math-agents/issues/110851) and [#115234](https://github.com/lefttosolve2/open-math-agents/issues/115234). All of them concern that same packing statement, not item 8.
- A web search for the question and for a cutoff of five occurrences found nothing on it.

## Credit

The question, the definitions and the anchors are due to Natasha Blitvić, Mohammed Slim Kammoun and Einar Steingrímsson. The pair was found by an automated search, recomputed by hand, and recomputed again here.

Found by the arXiv sweep (../arxiv-sweeps/) and checked by hand; not refereed.
