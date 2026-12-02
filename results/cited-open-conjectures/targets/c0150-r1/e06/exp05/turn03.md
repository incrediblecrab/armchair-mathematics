REPORT:

Neither recursive pair is a counterexample. At order 25, one tree has **0** proper colorings of weight 10 and the other has **4**. At order 101, the counts at weight 43 are **288** and **416**. These are the first unequal coefficients of the stable principal specializations, not just differences in a cut profile.

| Order | First unequal coefficient, \(A,B\) | Full values at \(q=3\), modulo \(998244353\) | First unequal edge-cut layer |
|---:|---|---|---:|
| 25 | \([q^{10}]: 0,\ 4\) | \(361966668,\ 827103131\) | 5 cuts |
| 101 | \([q^{43}]: 288,\ 416\) | \(474217112,\ 297655991\) | 11 cuts |

To rebuild the pairs, take seed edges \(01,02,03,34,45\), rooting at \(0\) for \(A\) and at \(3\) for \(B\). At each lift, join disjoint copies by their roots along \(A-A-o-B-B\) versus \(A-B-o-A-B\), with the new singleton \(o\) as root. For the integer certificate through degree \(d\), I computed the root-color polynomials
\[
F_{T,c}=q^c\prod_{U\text{ child branch}}\ \sum_{\substack{0\le b\le d\\b\ne c}}F_{U,b}\pmod{q^{d+1}}
\]
and summed over \(0\le c\le d\). No omitted color can contribute at weight at most \(d\).

The cut-matching mechanism worked **better than predicted**: all component-size profiles, even with the root component marked, agreed through 4 and 10 arbitrary cuts, respectively. At 5 cuts, partition \((2,2,2,3,3,13)\) occurred **11 versus 10** times; at 11 cuts, \((2^6,3^4,26,51)\) occurred **1029 versus 1028** times. Thus the lift delayed the first discrepancy but did not eliminate it. Both proposed candidates are ruled out independently; higher lifts and Conjecture 2.11 remain open.
