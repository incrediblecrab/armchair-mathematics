REPORT:

**No counterexample occurs in H2.** The identity and coordinate swap give different dual Chow polynomials, so the relative position of the rows matters. Nevertheless, every twist in the specified family has **nine distinct negative dual Chow zeros**.

The five-point subsets of \(\mathbb F_3^2\) form two affine orbits: the specified seed \(S\) has orbit size 72, and \(C=\{(0,0),(1,0),(2,0),(0,1),(0,2)\}\) has orbit size 54. Together these exhaust all \(\binom95=126\) subsets. Independent translations of the two pieces extend to shears in \(\mathbb F_3^4\), so testing all 48 relative linear maps for each of the four ordered pairs covers the family.

For each of those 192 cases, I computed all \(2^{14}\) dual ranks, extracted the flats, and applied Propositions 4.6–4.7. The table gives all seven exact polynomials in the form \(H^*(x)=\sum_{k=0}^4\gamma_k x^k(1+x)^{9-2k}\). “Aligned” counts directions containing a full three-point affine row in both pieces. Flag enumeration via Theorem 4.9 independently reproduced each polynomial.

| Pair | Aligned | Twists per ordered pair | \((\gamma_0,\gamma_1,\gamma_2,\gamma_3,\gamma_4)\) |
|---|---:|---:|---|
| \(S,S\) | 1 (identity) | 12 | (352, 222664, 6588021, 28833417, 17809978) |
| \(S,S\) | 0 (swap) | 36 | (356, 226316, 6706161, 29365313, 18142674) |
| \(S,C\) or \(C,S\) | 1 | 24 | (350, 221452, 6562252, 28786910, 17828510) |
| \(S,C\) or \(C,S\) | 0 | 24 | (352, 223180, 6612562, 28995264, 17951462) |
| \(C,C\) | 2 | 8 | (346, 218460, 6479255, 28474343, 17674270) |
| \(C,C\) | 1 | 32 | (347, 219252, 6499109, 28549779, 17717260) |
| \(C,C\) | 0 | 8 | (348, 220044, 6518963, 28625215, 17760250) |

**Common root certificate.** Write \(G(t)=\sum_k\gamma_k t^k\). Across all seven quartics, the respective minima of
\[
G(0),\quad -26^4G(-1/26),\quad 5^4G(-1/5),\quad -G(-1),\quad \gamma_4
\]
are \(346,\ 24221532,\ 10192680,\ 4538932,\ 17674270\). Thus every \(G\) changes sign in each of the four intervals cut out by \(0,-1/26,-1/5,-1,-\infty\), giving four distinct negative roots. Exact square-free Sturm variations were also \((4,0)\) at \((-\infty,0)\) in every case. Each root lifts to two distinct negative reciprocal zeros of \(H^*\); the ninth is \(-1\).

For the seed, the identity has one seven-point plane and the swap has none. Within every fixed pair of plane restrictions, aligning one more full-row direction lowers all five gamma coefficients, but never breaks the common separators. This rules out the proposed family as a source of counterexamples and is consistent with Conjecture 7.3.
