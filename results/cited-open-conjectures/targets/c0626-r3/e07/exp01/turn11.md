REPORT:

All seven splits are excluded. **Every 23-term sequence over \(G=C_4\oplus C_2^8\) has an indexed 12-term zero sum**, so \(s_{12}(G)=23\). This verifies the predicted equality at \(k=\lceil D(G)/4\rceil=3\). The proposed counterexample route is dead; this does not decide the conjecture for all groups or multipliers.

**Reduction to one exact search.** Suppose 23 terms miss 12. Append the negative of their sum. The resulting 24 terms still miss 12: any 12-term zero sum using the appended term would have a 12-term zero-sum complement among the original terms. They also miss 4. Indeed, any 15 terms contain a zero sum of length 4, 8, or 12 by Lemma 2.1. Starting with a zero 4-set, apply this first to 15 remaining terms and, if it supplies another 4-set, once more. Every outcome gives 12. Complementation now excludes 20.

Translate so at most 12 labels have odd \(C_4\) coordinate. Pair all odd labels with each other, then form even-even pairs until there are six pairs. The six pair sums and twelve singletons lie in \(C_2^9\). Their nine binary sum checks and one singleton-parity check leave a kernel \(W\subseteq\mathbf F_2^{18}\) of dimension **at least 8**, containing the all-ones word. Counting each pair coordinate twice, every word of \(W\) has even expanded weight and avoids weights \(4,12,20\).

**Exact obstruction.** Such a \(W\) must contain a dimension-five subcode through the all-ones word whose expanded weights are all divisible by eight. To see why, let \(e_j\) be the elementary symmetric Boolean polynomial on the 24 expanded coordinates. On even words, \((1+e_2)e_4\) detects weight \(4\bmod 8\), so it vanishes on \(W\). Its sixth polarization is the sum over the 15 perfect matchings of products of the polar form of \(e_2\): both alternating forms equal one on six distinct coordinate vectors. Thus that polar form has rank at most four on \(W\); three orthogonal hyperbolic pairs would give value one. An isotropic subspace of codimension at most two contains the all-ones word, which is radical. There \(e_2\) is linear, and taking its kernel costs at most one more dimension, giving the claimed subcode.

For this five-dimensional seed, write its expanded columns as \((1,x)\), \(x\in\mathbf F_2^4\). Every nonconstant row combination has weight 8 or 16, so the 15 nonprincipal Walsh coefficients of the column multiplicities are all \(\pm8\). Exact inversion of all \(2^{15}\) sign patterns, followed by placement of the six equal-column pairs, gave:

| Nonzero column multiplicities | Seeds | Seed/pair placements | Affine orbits | Orbits admitting dimension 8 |
|---|---:|---:|---:|---:|
| One 8, eight 2s | 240 | 57,120 | 6 | 0 |
| Six 4s | 448 | 63,168 | 4 | 0 |

For each orbit, the search checked all \(2^{18-5}=8192\) quotient cosets, retaining a coset only if **every** word had allowed expanded weight. Each orbit admitted a two-dimensional quotient subspace, but none admitted a three-dimensional one. Thus the exact maximum is **7**, one dimension short of what a miss requires. This excludes actual codes, not merely candidate weight enumerators.

The bound is sharp: eleven zeros, three copies of a \(C_4\) generator, and one copy of each of the eight \(C_2\) basis vectors give 22 terms with \(N_{12}=0\). Every 12-selection must use a nonzero term, and those eleven nonzero terms are zero-sum-free.
