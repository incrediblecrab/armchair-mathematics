REPORT:

**The proposed construction is impossible, even without Singer symmetry.** Exact coverage would force every selected cell to have at least **7** other selected cells transposition-adjacent to it in both halves. Unique coverage permits **0**: such a pair contains centers \(e\) and \(f=st e\), with \(s,t\) disjoint transpositions, so the odd permutation \(te=sf\) is covered twice. The 858 Singer split representatives and the proposed count of \(14!\) centers are correct. This rules out the hypothesis, not an unrestricted tiling of \(S_{16}\).

**Exact certificate.** Anchor a selected cell and index the two halves so it is the identity coset in each. Let \(M\) be the split’s \(240\times240\) pairing matrix; it preserves relative parity. On \(S_8/H\), with \(H=\mathrm{PSL}(2,7)\) acting on \(\mathbb P^1(\mathbb F_7)\), let \(A\) sum all 28 position swaps. Form the primitive integer vector
\[
u=\operatorname{prim}\!\left(\prod_{k\in\{28,4,2,-4,-2,-8,-28\}}(A-kI)\,\delta_H\right),
\qquad u(H)>0.
\]
Define \(g\) by the following exact census; the odd cosets with \(u=4\) are precisely the 28 neighbors of \(H\).

| Relative half parity | \((u,g):\text{multiplicity}\) |
|---|---|
| Even | \((14,20):1,\ (6,0):14,\ (0,3):28,\ (-1,0):56,\ (-2,4):21\) |
| Odd | \((4,-1):28,\ (0,0):57,\ (-2,0):14,\ (-4,0):21\) |

The global swap equations force \(u^\top M g=0\). To reproduce this check, extend \(h=u\otimes g\) by zero off the anchored split, and let \(T\) sum all 120 swaps. On the 231 cycle types of \(S_{16}\), compute \(Bv(\lambda)=\sum_t v(\operatorname{type}(t p_\lambda))\), where \(p_\lambda\) is any representative and \(t\) ranges over all transpositions. The integer class vector
\[
D=\frac{16!}{(120!)^2}\prod_{k=1}^{120}(k^2I-B^2)\,\delta_{1^{16}}
\]
had \(BD=0\), 113 nonzero entries, and \(D(1^{16})=1549729109712\). Thus convolution by \(D/16!\) is the orthogonal projector \(P\) onto \(\ker T\): its polynomial in \(T\) has constant term one and its image lies in the kernel.

Only split-preserving permutations contribute to \(16!\langle h,Ph\rangle\). Summing
\[
D(\operatorname{type}(\alpha\oplus\beta))\,
\langle u,\alpha u\rangle\,\langle g,\beta g\rangle
\qquad(\alpha,\beta\in S_8)
\]
by pairs of half cycle types gave equal positive and negative magnitudes, both **26,989,881,360,456,591,360**. Hence \(Ph=0\). Exact coverage for the even-center indicator \(F\) requires \(F-\mathbf1_{\rm even}/120\in\ker T\). Since \(u\) sums to zero on each parity, this gives \(u^\top M g=\langle h,F\rangle=0\).

Finally, the anchored even-half contribution to \(u^\top M g\) is at least \(14\cdot20-21\cdot2\cdot4-28\cdot1\cdot3=28\), by oppositely sorting the remaining values. The odd-half contribution is at least \(-4c\), where \(c\) counts adjacent-to-adjacent partners. Thus \(0\ge28-4c\), or \(c\ge7\). This contradicts unique coverage on the anchored split before any Singer propagation.
