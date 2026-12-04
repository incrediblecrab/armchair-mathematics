REPORT:

No counterexample occurs in the prescribed Pappus relaxation scan. Of **4,251,528 integral divisors** (236,196 height profiles at \(1\le a\le18\)), exactly 30,025 had \(V=\deg(D^3)>0\) and \(P=-\chi_M([L_D^{-1}])<0\). None was nef. The largest drop surviving relaxed nefness was **\(\Delta P=-146\)**, from \(378\) to \(232\). The largest drop ending at big-nef equality was \(-40\), from \(40\) to \(0\).

**Exact exclusion.** Among the 30,025 wrong-sign cases, 116 passed all line inequalities \(\delta_L\ge0\), and 21 passed all point-square inequalities; **none passed both**. Of the 3,613 wrong-sign cases with comparator \(P=0\), none even passed the line inequalities. The point-square test is necessary: at \(p\), put \(R=a-\sum_{L\ni p}b_L\) and \(t_H=c_H-\sum_{p\in L\subset H}b_L\) for \(H\ni p\). A point-interval witness gives residual weights \(z_q\ge0\) totaling \(R\) and covering every \(t_H\ge0\). The line inequalities give \(\sum_{H\supset pq}t_H\le R\), so
\[
\sum_{H\ni p}t_H^2
\le \sum_{q\ne p}z_q\sum_{H\supset pq}t_H
\le R^2.
\]

**Rebuildable extrema.** The line order is \(07,08,09,78,79,89\); the triple order is \(078,079,089,789\). Both examples have \(b_{12}=0\), all other unlisted line heights zero, and \(s=1\).

| \(a\) | Six line heights | Four triple heights | Comparator \(c_Q\) | Comparator \((V,P)\) | Relaxed \((V,P)\) |
|---:|---|---|---:|---:|---:|
| 18 | \(2,4,4,4,4,2\) | \(8,10,10,10\) | 10 | \((3036,378)\) | \((1924,232)\) |
| 11 | \(0,0,0,0,4,4\) | \(0,4,4,10\) | 8 | \((523,40)\) | \((227,0)\) |

For every common plane, the minimum \(m_H\) is its largest contained line height: it contains at most one marked line. Use \(c_H=m_H+1\) on the eight unsplit four-point planes and \(m_H\) on the common triples. On each new triple the minimum is its largest incident star sum; on \(Q\) it is the maximum of the four star sums and three perfect-matching sums.

The stated local defect identity held on all 236,196 profiles. Independent simplicial Chow and K-ring computations reproduced both rows. For the relaxed examples, the exact budgets required by the empty, worst point, and worst line intervals ending at \(E\) were respectively \((38/3,16,18)\) and \((11,11,10)\), certifying nefness at the displayed \(a\). Thus the relaxation produces genuine Euler-score drops, but **this bounded family does not falsify the conjecture**.
