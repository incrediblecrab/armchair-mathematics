# Already known: alternating received words do not maximize the posterior entropy for three deletions

**Witness:** n = 64, k = 3: the received word (01)¹⁶(10)¹⁶ has strictly larger posterior entropy than (01)³², by about 1.19 × 10⁻⁴ bits.

**Already known.** The same counterexample (the same word at n = 64, k = 3, the same margin) was posted on November 19, 2026 by Yongxian Zhang in the public repository [mxym/math, pull request #158](https://github.com/mxym/math/pull/158), AI-assisted and unreviewed. Our pipeline found it independently on December 2, 2026, two weeks later. This folder is kept as an independent recomputation; it claims nothing new.

**In plain words:** A uniformly random binary string loses exactly k of its symbols in transmission, and the receiver sees the remaining n symbols, y. How uncertain is the receiver about what was sent? The uncertainty is measured by the entropy of the posterior on the possible inputs. Each input x is weighted by the number of ways y sits inside it as a subsequence. Since 2015 it has been conjectured that the alternating strings 0101… and 1010… are the received words that leave the most uncertainty. This is proved for one and two deletions. For three deletions it fails at n = 64: the word (01)^16 (10)^16, which is alternating except for a doubled 1 in the middle, has posterior entropy 15.5311827 bits, against 15.5310641 bits for (01)^32. The margin is tiny, about 1.19 × 10⁻⁴ bits, but the comparison is exact.

## The statement

The conjecture is due to Arash Atashpendar, Andrew William Roscoe and Peter Y. A. Ryan, *Information leakage due to revealing randomly selected bits*, Security Protocols XXIII (Springer, 2015), pages 325–341. We did not read that paper. Its wording is quoted below from two restatements, read from the rendered pages.

**Arash Atashpendar, Marc Beunardeau, Aisling Connolly, Rémi Géraud, David Mestel, Andrew William Roscoe and Peter Y. A. Ryan,** *From clustering supersequences to entropy minimizing subsequences for single and double deletions*, [arXiv:1802.00703v2](https://arxiv.org/abs/1802.00703v2).

- Page 1 sets up the problem: "A random bit string y of length n emitted from a memoryless source is transmitted via an i.i.d. deletion channel such that a shorter bit string x of length m (m ≤ n) is received as a subsequence of y, after having been subject to n − m deletions."
- Page 2 defines the weights: the weight of y "is given by the number of occurrences or embeddings of a fixed subsequence in its compatible supersequences, i.e., the number of distinct ways x can be extracted from y upon a fixed number of deletions, denoted by ω_x(y)".
- Page 2 states the conjecture: "Furthermore, in the same work [2] it is conjectured that the constant subsequences consisting of all 1's or all 0's (i.e., x = 11…1 and x = 00…0) and the alternating 1's and 0's (i.e., x = 1010… and x = 0101…), minimize and maximize the said entropy, respectively." Reference [2] (page 25) is the 2015 paper above.
- Page 17: "the original entropy maximization conjecture remains an open problem."

**Haobo Ma and Wenlin Zhang,** *Maximal input entropy for binary two-deletion and two-insertion channels*, [arXiv:2611.01064v1](https://arxiv.org/abs/2611.01064v1) (October 31, 2026), the citing paper. In their notation n is the received length.

- Page 1: Atashpendar et al. "describe the conjecture that constant words minimize the entropy and alternating words maximize it."
- Page 2: "For finite binary words u and v, let e(u, v) be the number of increasing index sets of v whose selected symbols form u." The page also defines A_n = 0101… of length n, f(t) = t log t, Φ_{D,k}(y) = Σ_{x∈{0,1}^{n+k}} f(e(y, x)) and Z_{D,k} = 2^k C(n + k, k).
- Page 3, Lemma 2.1: H_{D,k}(y) = log Z_{D,k} − Φ_{D,k}(y)/Z_{D,k}. Theorem 2.2 proves that the maximizers of H_{D,2} are exactly A_n and its complement for every n ≥ 1.
- Page 10: "If a histogram has c_j distinct words of embedding multiplicity j, then Q = ∏_j j^{j c_j} is an integer and Φ = log Q. At fixed received length and radius, normalization is constant, so integer ordering of Q gives exact entropy ordering, including all ties." Proposition 6.1(1): for three deletions and 1 ≤ n ≤ 12 the maximizers are exactly A_n and its complement.
- Page 11, Conjecture 6.2: "For every n ≥ 1, the only maximizers of H_{D,3} are A_n and Ā_n. For every n ≥ 7, the only maximizers of H_{I,3} are A_n and Ā_n."

**How the conjecture is read here.** The original is a prose conjecture, and it states no restriction on n or k. Arash Atashpendar's thesis ([arXiv:2003.11663](https://arxiv.org/abs/2003.11663), printed page 44) shows the experiment behind it: n = 8 and m = 5 only, after which "The presented empirical results validate our conjecture that … the alternating zeros and ones string gives the maximum entropy."

So "for all lengths and all numbers of deletions" is a reading, though the natural one, and it is how both papers above treat the conjecture. The first part of Ma and Zhang's Conjecture 6.2 states it explicitly for k = 3 and every n.

## The witness

The witness is n = 64 received symbols and k = 3 deletions, with transmitted length 67, and the received word

y = (01)^16 (10)^16 = 0101…01 10…1010,

which alternates everywhere except at positions 32 and 33, where two 1s meet.

**The histograms.** Both y and A₆₄ have 50184 distinct supersequences x of length 67 with e > 0, and both totals Σ e(·, x) equal Z = 8 · C(67, 3) = 383240.

**The exact comparison.** Q(y)/Q(A₆₄) = 3^28089 · 5^75 · 11^4158 · 13^65 · 17^4352 · 67^134 / (2^76566 · 43^258).

- The numerator has 77921 bits and the denominator 77966 bits, so Q(y) < Q(A₆₄).
- Since H = log Z − log Q / Z with Z the same for both, H_{D,3}(y) > H_{D,3}(A₆₄).
- Numerically, H(y) = 15.5311827 bits and H(A₆₄) = 15.5310641 bits, a difference of 1.1867 × 10⁻⁴ bits.
- The complement of y gives the same histogram, so y also beats Ā₆₄.

So A₆₄ is not a maximizer of H_{D,3}, even a weak one. This refutes:

- the maximization half of the conjecture of Atashpendar, Roscoe and Ryan, read for all n and k;
- the first part of Ma and Zhang's Conjecture 6.2.

**The family.** For y_n = (01)^{n/4} (10)^{n/4}, the alternating word wins for n = 12, 16, …, 60. The sign changes between 60 and 64:

| n | 52 | 56 | 60 | 64 | 68 | 72 |
|---|---|---|---|---|---|---|
| H(y_n) − H(A_n), bits | −8.61 × 10⁻⁴ | −4.56 × 10⁻⁴ | −1.36 × 10⁻⁴ | +1.19 × 10⁻⁴ | +3.23 × 10⁻⁴ | +4.88 × 10⁻⁴ |

The signs are exact (integer comparison of Q), and the differences are floating-point values for orientation.

**For contrast:** with k = 2 at n = 64, A₆₄ beats y, as Ma and Zhang's Theorem 2.2 requires.

## How it was checked

`src/final_check.py` (standard library, exact integers, about 15 s on GitHub Actions) checks:

- **Method A.** All 2^k C(n + k, k) insertion events are enumerated, that is, the split points of y and the inserted bits. The number of events that produce x is e(y, x), because each embedding of y in x is exactly one event.
- **Method B.**
  - The distinct supersequences are counted against Levenshtein's formula Σ_{i≤3} C(67, i) = 50184, which does not depend on y.
  - Each e(y, x) is recounted by a banded subsequence-counting dynamic program. An unbanded program agrees on 3000 supersequences, and a band that is too narrow is shown to undercount.
  - Both histograms agree with method A.
- **A printed anchor.** A₆₄'s histogram equals the closed form of Ma and Zhang's Theorem 5.3 (page 9). That closed form also matches method A for n = 4..20 and at every length in the family scan.
- **The exact comparison, two ways.** By the prime exponents of Q(y)/Q(A₆₄), matching the factorization above, and by explicit big integers Q(y) and Q(A₆₄), each about 1.2 million bits.
- **Controls.**
  - k = 2 at n = 64 goes the other way.
  - An exhaustive search over all received words of length n = 1..9 returns exactly A_n and its complement as the k = 3 maximizers, which agrees with Proposition 6.1(1).
  - The family scan n = 12..72 is done by method A. Method B confirms the n = 60 side of the sign change.
- **Planted defects.** The gate must catch each of these:
  - a histogram with one supersequence moved, which breaks the total;
  - insertions of zeros only, which break the total and the supersequence count;
  - a word compared with itself, which must give an exact tie in both comparisons.

## What is not claimed

- The smallest failing length is not known. Ma and Zhang certify n ≤ 12, and only this one family was scanned.
- Larger numbers of deletions were not tested. For k = 1 and k = 2 the alternating word is the maximizer (Shubhransh Singhvi, Omer Sabary, Daniella Bar-Lev and Eitan Yaakobi for k = 1; Ma and Zhang, Theorem 2.2, for k = 2), so k = 3 is the first number of deletions at which the conjecture fails.
- The minimization half (constant words minimize) is untouched.
- The insertion half of Conjecture 6.2 (H_{I,3}) is untouched.
- The entropy gap is very small. The conclusion rests on the exact integer comparison, not on floating point.
- The 2015 original was not read. The statement is quoted from the two restatements above.
- This is unrefereed, and has not been seen by the authors or by a specialist.

## Prior work checked (December 2, 2026)

- **arXiv versions.** [arXiv:2611.01064](https://arxiv.org/abs/2611.01064) has only version 1. [arXiv:1802.00703](https://arxiv.org/abs/1802.00703) has versions 1 and 2. Arash Atashpendar, David Mestel, Andrew William Roscoe and Peter Y. A. Ryan ([arXiv:1807.11609](https://arxiv.org/abs/1807.11609), page 10) still call the maximization open.
- **lefttosolve.** [lefttosolve.com/p/arxiv-2611.01064](https://lefttosolve.com/p/arxiv-2611.01064) and lefttosolve.com/p/arxiv-1802.00703 return 404.
- **open-math-agents.** In [lefttosolve2/open-math-agents](https://github.com/lefttosolve2/open-math-agents), `proofs/arxiv-2611.01064.lean` returns 404 through the contents API. `statements/arxiv-2611.01064.lean` returns 404 from raw.githubusercontent.com, though a positive control there was rate-limited. The hand check of the same day also found neither file, and a pull-request search found none that mentions the id.
- **Web search.** This found the k = 1 and k = 2 resolutions and nothing that reports a failure of the alternating maximizer.

## Credit

The conjecture is due to Arash Atashpendar, Andrew William Roscoe and Peter Y. A. Ryan. The restatement, the k = 2 theorem, the histogram closed form, Proposition 6.1 and Conjecture 6.2 are due to Haobo Ma and Wenlin Zhang.

The witness was found by an automated pipeline. It was then recomputed by independent code and checked by hand.

Found autonomously by the frozen version-2 pipeline ([cited-open-conjectures](https://github.com/incrediblecrab/armchair-mathematics/tree/cited-open-conjectures/results/cited-open-conjectures), run [targets/c0105-r1](https://github.com/incrediblecrab/armchair-mathematics/tree/cited-open-conjectures/results/cited-open-conjectures/targets/c0105-r1)) given only the citing paper and the statement's label, then checked by hand; not refereed.
