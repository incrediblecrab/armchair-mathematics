# Already known: Chen's infinite q-log-convexity conjectures fail at the third iterate

**Witness:** H³{P_n(x)} at index 5 has coefficient −2761419280 at x²⁷; H³{M₂ₙ(x)} at index 5 has coefficient −2905300995989576 at x²⁶.

**Already known.** Both conjectures were disproved by Dylan Z. Liu, *Two counterexamples to infinite q-log-convexity conjectures of Chen*, [Zenodo record 23448071](https://zenodo.org/records/23448071) (deposited October 18, 2026; the record's own date is October 11, 2025). Liu uses the same certificate: the third log-convexity transform at index 5 has degree 34 and a negative leading coefficient, −32 for permutations and −14224 for matchings, computed from the three highest coefficients of seven consecutive polynomials via the hook-length formula. We found the failure independently on December 2, 2026; this folder is kept as an independent recomputation and claims nothing new. The misprint noted below in Chen's printed table is our own observation.

**In plain words:** In 2008 William Y. C. Chen guessed that two lists of polynomials, one counting shuffles of a deck by their longest rising run and one counting ways to pair up points by how tangled the pairs are, pass a test of "smooth growth" no matter how many times the test is repeated. A computer check finds that both lists fail the test the third time it is applied, already for small decks and few points. So both guesses are false as stated.

## The statements

From W. Y. C. Chen, *Log-concavity and q-Log-convexity Conjectures on the Longest Increasing Subsequences of Permutations*, [arXiv:0806.3392v2](https://arxiv.org/abs/0806.3392v2), quoted from the rendered pages.

Page 1 (abstract): "Let P_{n,k} be the number of permutations π on [n] = {1, 2, . . . , n} such that the length of the longest increasing subsequences of π equals k, and let M_{2n,k} be the number of matchings on [2n] with crossing number k. Define P_n(x) = Σ_k P_{n,k} x^k and M_{2n}(x) = Σ_k M_{2n,k} x^k."

Page 1: "**Conjecture 1.4** *The polynomial sequence {P_n(x)} is ∞-q-log-convex.*"

Page 2: "**Conjecture 1.8** *The polynomial sequence {M_{2n}(x)} is ∞-q-log-convex. Furthermore, the polynomials M_{2n}(x) are log-concave of any order with respect to ∞-q-log-convexity.*" Only the first sentence is addressed here.

Page 5, the definition: "we define the operator ℋ which maps a polynomial sequence {A_i(q)}_{i≥0} to a polynomial sequence {B_i(q)}_{i≥0} given by B_i(q) := A_{i−1}(q)A_{i+1}(q) − A_i(q)². [...] In general, we say that {A_i(q)} is k-q-log-convex if the coefficients of ℋ^k{A_i(q)} are nonnegative, and that {A_i(q)} is ∞-q-log-convex if ℋ^k{A_i(q)} is nonnegative for every k ≥ 1." Page 5 also fixes the crossing number: "the crossing number of a noncrossing matching equals one", so M_2(x) = x, as printed on page 5.

## The certificate

Index the sequences by n, so A_n = P_n(x) and A_n = M_{2n}(x). ℋ³ at index 5 uses only A_2, …, A_8, so the starting index of the sequence does not matter.

- **Conjecture 1.4.** ℋ³{P_n(x)} at index 5 has the coefficient **−2761419280** at x²⁷. Its negative coefficients run from x²⁷ to x³⁴. So {P_n(x)} is not 3-q-log-convex.
- **Conjecture 1.8, first sentence.** ℋ³{M_{2n}(x)} at index 5 has the coefficient **−2905300995989576** at x²⁶. Its negative coefficients run from x²⁶ to x³⁴. So {M_{2n}(x)} is not 3-q-log-convex.
- In the range checked, ℋ¹ and ℋ² have no negative coefficient: indices 2 to 9 and 3 to 8, from P_1 to P_10 and from M_2 to M_20. The first failure is at the third iteration.

Both coefficients come out the same from Chen's own printed polynomials (P_2 to P_8 on pages 2 and 3, M_4 to M_16 on pages 5 and 6) and from our recomputation.

Chen writes on page 5: "When 1 ≤ n ≤ 16, we find the polynomial sequence {P_n(x)} log-concave of order 3 with respect to 3-q-log-convex. This leads us to surmise the polynomial sequence {P_n(x)} is ∞-q-log-convex." If this sentence means that ℋ³{P_n(x)} has no negative coefficient for these n, it conflicts with the computation above, which uses only P_2 to P_8. We do not know what was computed there, and a specialist should look at the difference.

**A misprint, found along the way.** On page 6 the x⁴ coefficient of M_20(x) is printed as 250367036 (rendered at 600 dpi). Our recomputation gives 250367636. The printed coefficients of M_20 sum to 654728475, which is 600 less than 19!! = 654729075, the number of matchings of [20]. With 250367636 the sum is exactly 19!!. M_20 does not enter either certificate.

## How it was checked

`src/final_check.py` uses only the Python standard library and exact integers. Each step is done two ways.

- **P_n(x).** Computed with the RSK identity P_{n,k} = Σ (f^λ)² over partitions λ ⊢ n with λ_1 = k, using the hook length formula, for n ≤ 10. Recomputed by brute force over all n! permutations with patience sorting for n ≤ 9. Both agree with Chen's printed P_1 to P_10.
- **M_{2n}(x).** Computed by counting oscillating tableaux with at most k rows (the Chen–Deng–Du–Stanley–Yan bijection) for n ≤ 10. Recomputed by brute force over all matchings of [2n] for n ≤ 7, with the crossing number taken from its definition. Every row sums to (2n−1)!!. They agree with Chen's printed M_2 to M_18, and with M_20 except for the misprint above. The certificate uses M_4 to M_16. M_16 (n = 8) rests on the walk count, Chen's printed table and the row sum, but not on brute force.
- **ℋ.** Iterated on coefficient lists. Independently, ℋ³ at index 5 was computed by Kronecker substitution, evaluating each polynomial at x = 2⁶⁴⁰ as one big integer and reading off the signed digits.
- **Planted defects.** The gate rejects a printed coefficient that is off by one, catches a perturbed P_8 by both ℋ methods, and checks the negativity detector on (1+x)^i (ℋ = 0) and on A_i = i (ℋ = −1). It also shows that multiplying every M_{2n} by x moves the negative coefficient from x²⁶ to x³⁴. The exponents stated above therefore depend on Chen's convention M_2 = x, but their signs do not.

Gate output on GitHub Actions (December 2, 2026): 31 of 31 checks passed.

## What is not claimed

Conjectures 1.4 and 1.8 are refuted only as Chen wrote them, with ℋ^k for every k ≥ 1. Nothing is claimed about his other conjectures:

- log-concavity and ∞-log-concavity of P_n(x) and M_{2n}(x) (1.1, 1.2, 1.5, 1.6);
- strong q-log-convexity (1.3, 1.7);
- the second sentence of 1.8.

Conjecture 1.9 on the Boros–Moll polynomials is **not** refuted. For 4^m times the m-th Boros–Moll polynomial, m = 0 to 18, ℋ¹ to ℋ⁵ have no negative coefficient at any index where they are defined. Scaling by 4^m does not change any sign. It remains open as far as we know.

## Prior work checked (December 2, 2026)

- arXiv lists two versions of 0806.3392; v2 (June 22, 2008) is the one used here.
- Ernest X. W. Xia, [arXiv:2610.18235v1](https://arxiv.org/abs/2610.18235) (page 39), writes that Conjectures 1.2 to 1.4 "remain open in general". He notes that Miklós Bóna, Marie-Louise Lackner and Bruce E. Sagan ([arXiv:1511.08653](https://arxiv.org/abs/1511.08653), §6.3) verified ordinary q-log-convexity (ℋ¹ ≥ 0) of {P_n(x)} up to n = 50.
- lefttosolve.com has no page for arxiv-0806.3392.
- A search of lefttosolve2/open-math-agents found nothing for the id or for "q-log-convex", apart from an unrelated MathOverflow statement.
- Web searches for the conjectures together with "counterexample" found no disproof.

## Credit

The conjectures, the printed tables and the definitions are William Y. C. Chen's. The oscillating-tableau count is due to William Y. C. Chen, Eva Y. P. Deng, Rosena R. X. Du, Richard P. Stanley and Catherine H. Yan (2007).

Found by the arXiv sweep (../arxiv-sweeps/) and checked by hand; not refereed.
