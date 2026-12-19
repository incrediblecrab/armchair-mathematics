REPORT:

No counterexample occurs in either proposed block. In the all-odd sector of \(G(2,5)\) fixed by permutations of the first four columns, the harmonic dimension is **exactly 3** in both multidegrees, classically and for formal \(q\).

| Multidegree | Target orbits | Hit columns of orders \(2,4,6\) | Rank over \(\mathbb Q\) at \(q=0\) | Rank over \(\mathbb Q(q)\) |
|---|---:|---:|---:|---:|
| \((4,4,3)\) | 554 | 739, 270, 38 | 551 | 551 |
| \((5,3,3)\) | 500 | 652, 238, 35 | 497 | 497 |

The formal ranks follow from an **all-orders check**, not just the matching screen modulo 1009. In distinct-monomial orbit sums, each hit-matrix entry counts ways to subtract the hit multidegree from one target column to recover the source orbit, weighting each way by \(1+q\) times the residual column degree in the sense \(1+q|s_j|\). Set \(F(s)=\prod_j\prod_{h=1,3,\ldots,|s_j|-2}(1+hq)\). Dividing target row \(t\) by \(F(t)\) and multiplying each order-\(k\) source column by \(F(s)\prod_{h=3,5,\ldots,k-1}(1+hq)\) gives \(A+uUV\), where \(A=M(0)\) and \(u=-2q/(1+5q)\). The only changed entries are order-four hits growing a column from size 3 to 7. Thus \(U\) selects the size-seven target rows (43 and 41 respectively), and \(V\) copies those rows of \(A\) with all but the order-four columns zeroed.

Eliminating the classical pivots of \(A\) in \(\left[\begin{smallmatrix}A&U\\V&0\end{smallmatrix}\right]\) leaves \(\left[\begin{smallmatrix}0&C\\D&E\end{smallmatrix}\right]\). In **both** blocks, exact rational elimination gave \(CD=0\) and \(\operatorname{rank}\binom{C}{CE}=\operatorname{rank}C=3\). Hence every row of \(CE^j\) remains in the row space of \(C\), so the entire residual matrix \(uC(I-uE)^{-1}D\) vanishes. The proposed obstruction is therefore ruled out at first order, second order, and every higher order in these two blocks. Conjecture 1.1 remains unresolved in general.
