REPORT:

**No counterexample: the mixed-cap hypothesis is ruled out for every rank \(7\le r\le18\), for arbitrary ground-set size and every block system satisfying the stated intersection bound.** In this range the gamma polynomial \(G\) has exactly \(\lfloor(r-1)/2\rfloor\) distinct negative roots. Thus every zero of \(H^*\) is strictly negative. This supports Conjecture 7.3 but does not settle it for other matroids.

**Why the certificate covers all block systems.** Put \(R=r-1\), \(B=\binom nR\), and let \(U\) denote the uniform gamma polynomial. For a cap of rank \(a\) on \(h\) elements, let \(\Delta_{a,h}\) be its single-cap correction and put
\[
T_{a,h}=\sum_{i=a}^{R}\binom hi\binom{n-h}{R-i}.
\]
This counts the \(R\)-subsets meeting the block in at least \(a\) elements. No \(R\)-subset can be counted by two caps: it would have size at least \(a_i+a_j-|H_i\cap H_j|\ge r\). Hence \(\sum_i T_i\le B\).

The corrections add directly in the incidence computation. A cap removes the uniform proper flats meeting its block \(H\) in at least \(a\) elements and inserts the flats \(H\cup J\), where \(J\subseteq E\setminus H\) and \(|J|<r-a\), at rank \(a+|J|\). Each inserted flat meets every other block \(H_k\) in **fewer** than \(a_k\) elements, so its lower interval is unaffected by the other caps. The unchanged proper flats have Boolean lower intervals. Consequently, with \(V_{a,h}=T_{a,h}U+B\Delta_{a,h}\),
\[
 B\,G=\left(B-\sum_i T_i\right)U+\sum_i V_{a_i,h_i}.
\]
It therefore suffices to find common sign separators for \(U\) and the \(V_{a,h}\); there is no need to assume any unverified packing is realizable.

**Exact all-\(n\) computation.** For an interval of rank difference \(k\), set \(A_{uv}=(-x)^k\) and \(D_{uv}=(-1)^k(1+x+\cdots+x^k)\). The kernel definitions give \(H^*=D^{-1}A\). I computed the single-cap corrections by this recurrence, grouping proper flats by their inside and outside counts. Writing \(h=a+1+s\) and \(n-h=r-a+t\), the two-color binomial counts give \(\deg_{s,t}\Delta_{a,h}\le R\), so \(\deg_{s,t}V_{a,h}\le2R\). Thus the triangular grid \(s+t\le2R\) determines the full expansion in \(\binom si\binom tj\), not just sampled values. The uniform term was expanded in \(\binom{n-r-1}{i}\).

Across the twelve ranks there were **40,554 nonzero Newton coefficient polynomials** and 11,292 zero ones. At the listed points \(-q_j\), every nonzero coefficient polynomial had strict sign \((-1)^j\), checked by integer evaluation. Constant terms and leading-degree coefficients were nonnegative, and strictly positive for the Newton weights at index zero. Since the binomial basis weights are nonnegative on the admissible integer grid, the signs persist for every parameter choice.

| \(r\) | Separator magnitudes \(q_1,\ldots,q_{\lfloor R/2\rfloor-1}\), starting nearest zero |
|---:|:---|
| 7 | \(1/16,1\) |
| 8 | \(1/32,1/2\) |
| 9 | \(1/64,3/16,1\) |
| 10 | \(1/128,1/8,1/2\) |
| 11 | \(1/256,1/16,1/4,2\) |
| 12 | \(1/512,1/32,3/16,1\) |
| 13 | \(1/1024,3/128,1/8,1/2,2\) |
| 14 | \(1/2048,1/64,3/32,1/4,1\) |
| 15 | \(1/4096,1/128,1/16,3/16,3/4,3\) |
| 16 | \(1/8192,3/512,1/32,1/8,1/2,2\) |
| 17 | \(1/16384,1/256,3/128,3/32,1/4,1,4\) |
| 18 | \(1/32768,1/512,5/256,1/16,3/16,1/2,2\) |

Together with \(0\) and \(-\infty\), each row gives one sign change per degree of \(G\), excluding even a repeated-root collision. Each negative gamma root lifts to two negative reciprocal roots of \(H^*\); the only possible remaining factor is \(1+x\).

**Explicit Sturm checkpoint.** The finite search also tested 12,644 shared-core/disjoint-petal profiles and 498 affine-plane profiles without a deficit. For one reproducible example, take \(r=9\) on \(\mathbb F_{11}^2\), impose cap 5 on each vertical line, and impose cap 8 on each nonvertical line after removing its point with first coordinate \(10\). The ascending gamma coefficients are
\[
(839649662721,\ 214674421851894,\ 3327757145952617,\
7091189838361135,\ 1244529596287198).
\]
Its square-free degree is \(4\), with Sturm variations \(4\) at \(-\infty\) and \(0\) at \(0\).
