REPORT:

**No counterexample. Every rank‑9 2-sum of two rank‑5 paving matroids along a common non-coloop has eight distinct negative dual Chow zeros.** This rules out both proposed wing families, including sizes beyond the search grid. It supports Conjecture 7.3 but does not settle it for other matroids.

Write \(H^*(x)=(1+x)^8G(x/(1+x)^2)\). The key certificate is that every such sum has the same signs:
\[
\begin{array}{c|rrrrr}
y&0&-1/32&-1/4&-1&-\infty\\ \hline
\operatorname{sign}G(y)&+&-&+&-&+
\end{array}
\]
Thus the quartic \(G\) has one root in each of four disjoint negative intervals. Each root \(y\) gives two distinct negative reciprocal roots of \(H^*\), since \(x+x^{-1}=1/y-2<-2\).

**Finite computations.** Direct inversion of the sign-twisted reversed characteristic kernel gave these seed coefficients, in ascending powers of \(y\):
   
| Switches | \(G_0\) | \(G_1\) | \(G_2\) | \(G_3\) | \(G_4\) |
|---|---:|---:|---:|---:|---:|
| 00 | 325 | 110311 | 2003420 | 4821691 | 937945 |
| 10 | 310 | 104685 | 1892043 | 4532645 | 877785 |
| 01 | 290 | 97063 | 1750174 | 4187636 | 810320 |
| 11 | 276 | 91893 | 1649444 | 3931352 | 758161 |

The switches genuinely interact: \(G_{11}-G_{10}-G_{01}+G_{00}\) has coefficient vector \((1,456,10647,32762,8001)\). For the polynomial-graph wings, the mixed vector was \((0,7,699,3986,1385)\) for **each** of \((m_1,m_2)=(2,2),(2,3),(3,3)\), and the mixed characteristic polynomial was \(z^2-z\). The root tests were on the individual sums, not the differences. The 528 single-hyperplane cases and 12 graph cases gave 286 distinct quartics; exact Sturm counting returned squarefree degree four and four negative roots for all 286.

**Why the certificate extends to unbounded wings.** For a pointed rank‑5 paving wing, let \(N=|E|-1\). Choose an off-\(p\) triple \(T\) uniformly, then choose \(e\) uniformly outside \(\operatorname{cl}(T+p)\). Put
\[
a=|\operatorname{cl}(T+p)|-1,\qquad b=|\operatorname{cl}(T+e)|.
\]
A deletion flat of rank three is a triple; it is a contraction flat exactly when its \(a=3\). A deletion hyperplane either spans \(p\) (type P) or does not (type O). A pair of deletion flats is a flat of the sum exactly when each side is a contraction flat whenever the other spans \(p\). Consequently, counts of flags in the sum are bilinear in the two wings’ counts of flags marked by these types: project a flag to both wings, discard repeats, and interleave the two projected flags subject to that flat condition.

Here is the wing profile used to reproduce the certificate. For \(j=0,1,2,3\), the entries for a flag whose largest selected small flat has size \(j\), with respectively no selected hyperplane, a P hyperplane, or an O hyperplane, are
\[
\binom Nj,\qquad
{\bf1}_{a>3}\frac{\binom N3}{\binom a3}\binom aj,\qquad
\frac{\binom N3(N-a)}{4\binom b4}\binom bj .
\]
Use \(j=0\) for no small flat; multiply by the usual subset-chain counts for smaller selected ranks. Mark a selected triple by \(a>3\). Averaging gives the actual marked flag counts: a P hyperplane is sampled by its \(\binom a3\) triples, while for a given triple in an O hyperplane there are \(b-3\) choices of \(e\), with \(4\binom b4=(b-3)\binom b3\).

Clear the positive denominator \(4\binom a3\binom b4\) on each wing. The resulting profile has total degree at most ten in nonnegative integer parameters: use \((a,b,N)=(3,4+j,b+1+k)\) or \((4+i,4+j,a+b-3+k)\). These cover all cells: in the first case \(p\) is not a coloop, and in the second the two distinct hyperplanes intersect exactly in \(T\).

Taking all forward differences at the origin through total order ten gave 196 nonzero wing vectors. Pairing them by the flag formula for \(G\) gave **nonnegative coefficients in the product binomial basis** for each signed evaluation below. The minimum constant coefficient over the four pairs of parameter regimes was strictly positive in every test:

| Signed quantity, after clearing wing denominators | Minimum constant coefficient |
|---|---:|
| \(G(0)\) | 144 |
| \(-32^4G(-1/32)\) | 656087152 |
| \(4^4G(-1/4)\) | 3682000 |
| \(-G(-1)\) | 1623584 |
| \([y^4]G\) | 808336 |

The binomial basis is nonnegative at every admissible integer parameter, so these strict signs survive both specialization and averaging. The interaction sought by the hypothesis is present, but it cannot destroy real-rootedness in this construction.
