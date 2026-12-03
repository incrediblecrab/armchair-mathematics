REPORT:

**No counterexample occurs in the specified range, at any stretch \(M\).** The horizontal-strip recursion of Lemma 4.9 tested 3,195 shape–content pairs across 52 two-step shapes. Exactly 113 had \(K(\kappa,a)=3\).

| Exact counts at \(M=1,2,3,4\) | 4 letters | 5 letters | 6 letters | 7 letters | Total |
|---|---:|---:|---:|---:|---:|
| \(3,5,7,9\) | 3 | 6 | 5 | 0 | 14 |
| \(3,6,10,15\) | 38 | 36 | 12 | 13 | 99 |

At \(M=2,3,4\), every stretched chain was a sum of \(M\) of the three original chains. Both corners can contribute without producing an extra tableau: for \((D,\kappa,E)=((3,2,1,0),(2,1,1),(4,3,2,1))\) and content \((1,1,1,1)\), the nonzero final-strip contributions at \(M=2\) are \(3,2,1\), from predecessor shapes \((4,2),(3,2,1),(2,2,2)\), respectively. Their sum is exactly \(6\).

**The all-\(M\) conclusion does not rely on extrapolation.** To bound the chain-polytope dimension, pad \(\kappa\) to the content length and split at each \(j\) where \(\sum_{i\le j}\kappa_i=\sum_{i\le j}a_i\). At level \(j\), the first \(j\) rows must then have reached their final lengths and stay fixed. In each resulting block with top row \(t\) of length \(b\), interlacing bounds coordinate \(i\) at local level \(r\) between \(t_{i+b-r}\) and \(t_i\). If \(f\) coordinates have unequal bounds, the fixed level sum leaves at most \(\max(0,f-1)\) degrees of freedom. Summing gave a dimension bound of **1 for all 14 linear cases** and **2 for all 99 triangular cases**. By the disjoint-row Pieri identification, these chain counts are stretched LR coefficients, hence polynomials in \(M\); their degrees are bounded by those polytope dimensions. The exact counts therefore determine \(2M+1\) and \(\binom{M+2}{2}\), respectively, for every \(M\ge1\).

The proposed extra-tableau mechanism is ruled out in this search range. The general conjecture remains undecided.
