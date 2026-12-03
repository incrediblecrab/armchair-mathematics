REPORT:

**No counterexample exists in the tested class.** At each of \(n=21,23,25,27,29\), the best balanced double comet is the unique minimizer, up to isomorphism, among trees formed by joining two equal-order, equal-radius branches through a new degree-two vertex. This includes nonisomorphic branch pairs. It does not settle the conjecture for other trees at these orders.

The enumeration covered **52,786 rooted trees**. Doubling each through a new center gave 52,781 strict losses, five ties, and no unresolved comparisons. Each tie was the winning comet itself. In the table, an entry \(L\) certifies that the indicated gap lies strictly between \(L/2^{48}\) and \((L+2)/2^{48}\).

| \(n\) | Rooted types | Winning comet | \(L\), winning gap | \(L\), smallest doubled noncomet gap |
|---:|---:|:---|---:|---:|
| 21 | 719 | \(C(5,11)\) | 386559926456 | 870124591810 |
| 23 | 1,842 | \(C(5,13)\) | 96637051129 | 270110432212 |
| 25 | 4,766 | \(C(5,15)\) | 24159197102 | 74578770359 |
| 27 | 12,486 | \(C(5,17)\) | 6039797882 | 17823077383 |
| 29 | 32,973 | \(C(6,17)\) | 1237445211 | 4259423075 |

The closest relative loss was at \(n=21\): start from \(C(5,11)\) and, at each hub, replace two leaves by one two-edge pendant path. Its gap divided by the winning gap lies strictly between \(2304/1024\) and \(2305/1024\). Thus even the closest doubled noncomet lost by a factor greater than \(9/4\).

**Exact computation.** Rooted trees were generated as multisets of rooted children. For each \((H,a)\), the computation formed the integer polynomials \(P=\det(xI-A_H)\) and \(D=\det(xI-A_{H-a})\). Deleting the center leaves two copies of \(H\), so interlacing gives \(\lambda_2=r=\rho(H)\). The doubled tree has characteristic polynomial \(P(x)(xP(x)-2D(x))\); its Perron root \(R\) is the largest root of the second factor. Both roots were enclosed by integer bisection. After removing zero roots and writing each factor as \(q(x^2)\), the exact test for \(t\ge\rho\) was that all Taylor coefficients of \(q\) at \(t^2\) are nonnegative. This works because \(q\) is monic and real-rooted. Subtracting the enclosures gives the gap certificates above.

**Why mixed pairs cannot win.** For branches with common radius \(r\), interlacing still gives \(\lambda_2=r\). Above \(r\), set \(F_i(x)=x-2D_i(x)/P_i(x)\). Each \(F_i\) is strictly increasing and vanishes at its doubled tree’s Perron root. The mixed tree’s Perron root is the zero of \((F_1+F_2)/2\), so it lies between the two doubled roots, strictly between if they differ. Its gap therefore cannot beat the better diagonal gap, and it can tie the comet only if **both** branches are the unique winning rooted type.
