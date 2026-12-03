REPORT:

**No counterexample in the tested family.** All 857 noncomplete sibling-pair allocations at depths \(h=3,4,5\) had strictly larger distance spectral radius than the complete tree of the same order.

At \(n=70\), let \(C=(8,4,0)\) and \(R=(4,4,4)\), where each entry counts the consecutive depth-4 vertices given two children in that root branch. For each tree, taking \(x=D^2\mathbf1\) gives the exact certificate
\[
\rho(C)\le \max_i\frac{(D_Cx_C)_i}{(x_C)_i}
=\frac{107993807}{235813}<458<461<
\frac{1763803}{3825}
=\min_i\frac{(D_Rx_R)_i}{(x_R)_i}\le\rho(R).
\]
Thus spreading the pairs **increases** the radius; the gap is in \([3.932007,3.932008]\).

For the full enumeration, \(x=D^{20}\mathbf1\) sufficed: every rival’s minimum component ratio exceeded its complete tree’s maximum. The smallest gap at each depth was also isolated exactly; the interval endpoints below are rational bounds rounded outward.

| \(h\) | Rivals tested | \(n\) at smallest gap | Rival vs. complete | Smallest \(\rho(R)-\rho(C)\) |
|---:|---:|---:|---|---|
| 3 | 16 | 40 | \((4,3,2)\) vs. \((4,4,1)\) | \([0.860160,0.860161]\) |
| 4 | 108 | 90 | \((8,7,7)\) vs. \((8,8,6)\) | \([0.609062,0.609063]\) |
| 5 | 733 | 186 | \((16,15,15)\) vs. \((16,16,14)\) | \([0.387010,0.387011]\) |

The closest rival at each depth moved just one sibling pair. Its penalty decreased with depth but remained strictly positive. This rules out the redistribution hypothesis over the specified range and supports, but does not prove, the general conjecture.
