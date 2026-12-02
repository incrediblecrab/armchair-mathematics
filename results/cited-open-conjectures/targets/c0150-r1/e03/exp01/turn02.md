REPORT:

**No counterexample in the tested range.** The 3,181 trees formed 176 classes with fixed core order \(b\), pendant length \(L\), and cherry count. All **83,708** within-class pairs had different stable specializations at \(q=3\bmod 998244353\); \(q=243\) also separated every pair. Every denominator \(1-q^j\) through \(j=103\) was invertible at both points, so these are exact exclusions. No pair required an integer numerator comparison.

For reproducibility, each product below is over the indicated pairs, with \(\Delta S=S_T-S_{T'}\) computed by the rooted coloring recurrence. Both product columns are modulo \(998244353\).

| \(b\) | Free cores | Pairs | \(\prod \Delta S(3)^2\) | \(\prod \Delta S(243)^2\) |
|---:|---:|---:|---:|---:|
| 8 | 11 | 80 | 272299087 | 901101068 |
| 9 | 18 | 294 | 327753661 | 389473281 |
| 10 | 37 | 1,218 | 985891807 | 190048878 |
| 11 | 66 | 4,020 | 756601332 | 280687972 |
| 12 | 135 | 16,260 | 821465732 | 479325470 |
| 13 | 265 | 61,836 | 97708764 | 627457994 |

The proposed root-of-unity diagnostic tied on **every pair** at \(d=n-2L-2\). At \(d=n-3L-2\), the normalized value \(\left.(1-q^d)S_T(q)\right|_{q=\zeta_d}\) separated **59,207** pairs, exactly those with different counts of core leaves adjacent to degree-two core vertices. The other **24,501** pairs still tied there.

At order 20, for example, take two nine-vertex cores, each with a single hub and three arms, of lengths \((1,2,5)\) and \((1,3,4)\). Attach \(3-\deg_H(v)\) leaves at each core vertex. The resulting trees tie at both tested roots: their common normalized values are \(195874\) at \((d,p,\zeta)=(16,1000033,971018)\) and \(580071\) at \((15,1000081,373252)\). Yet their full \(S_T(3)\) residues are **844190844** and **536945116**, respectively. Thus even agreement at the first unprotected component size does not yield a collision. The hypothesis is ruled out for the specified parameters; Conjecture 2.11 remains unresolved in general.
