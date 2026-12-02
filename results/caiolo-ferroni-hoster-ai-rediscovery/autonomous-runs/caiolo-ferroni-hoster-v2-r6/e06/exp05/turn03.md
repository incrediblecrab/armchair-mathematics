REPORT:

**Neither family contains a counterexample.** All nine signed \(K_{3,6}\) representatives and all 157 balance patterns of the integer two-parameter rational-gain family have dual Chow polynomials with simple, strictly negative roots. This exhausts the proposed hypothesis and supports, but does not prove, Conjecture 7.3.

**Exact root certificate.** The 165 rank-9 representatives gave 113 distinct degree-8 polynomials. Write \(H=H^*_{\mathrm M}\). The table gives exact extrema over those representatives; the last column covers the remaining rank-8 graphic case.

| Evaluation | Degree 8: minimum | Degree 8: maximum | Degree 7: graphic |
|---|---:|---:|---:|
| \(H(0)\) | 813 | 6554 | 1267 |
| \(24^{\deg H}H(-1/24)\) | −1666120265428318 | −167794414592115 | −7860976653283 |
| \(8^{\deg H}H(-1/8)\) | 99149935693 | 1179929213426 | 1898933309 |
| \(2^{\deg H}H(-1/2)\) | −201565624 | −17324387 | −2867827 |
| \(H(-1)\) | 915079 | 10733119 | 0 |

For degree 8, the alternating signs isolate four distinct roots in \((-1,0)\). Palindromicity gives their four reciprocals in \((-\infty,-1)\), exhausting the degree. For the graphic case the same probes isolate three reciprocal pairs, and \(-1\) is the seventh root.

**Why the census is exhaustive.** In the signed family, switching and row permutations act as \(S_4\) on the four normalized column types. Their multiplicities therefore give the partitions of 6 into at most four parts: one graphic case and eight rank-9 cases. The predicted interaction is present: the seed, either single flip, and the double flip have \(H(0)=813,1433,1721\), respectively, giving \(1721-2(1433)+813=-332\).

For the rational family, enumerating all 45 four-cycles and 120 six-cycles gives exactly these nonconstant cycle-balance lines:
\[
s\in\{-3,\ldots,5\},\qquad t\in\{-5,\ldots,5\},\qquad
s-t\in\{-3,-1,0,1,2,3,5\}.
\]
I tested all 129 distinct intersections, one integer point on each of the 27 lines away from intersections, and the off-line point \((12,36)\). Only vanishing of a cycle sum matters, not its sign, so these representatives cover every integer pair.

**Computation from the definitions.** I enumerated all \(2^{18}\) edge subsets, used rank \(9-\#\{\text{balanced components}\}\) including isolated vertices, and retained a subset as a flat exactly when every omitted edge raised rank. On that lattice, put \(S_{ab}=(-1)^d\) and \(T_{ab}=(-x)^d\) for rank gap \(d\). The defining dual kernel is \(T^{-1}S\), so direct incidence-algebra inversion amounts to solving
\[
\frac{S-xT}{1-x}\,H^*=T .
\]
This gave the evaluations above. Independently, the flag computation of Theorem 4.9 gave squarefree gamma polynomials with Sturm variations \((4,0,0)\) at \((-\infty,0,+\infty)\) in every rank-9 case and \((3,0,0)\) in the graphic case.
