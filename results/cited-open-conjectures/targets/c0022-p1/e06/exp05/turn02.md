REPORT:

**The full nonabelian Golay lift and all 2,047 central-line quotients fail distance-regularity by depth four.** None is a counterexample to the endpoint conjecture: in every case, two vertices at the same distance from the identity have different numbers of neighbors one shell nearer.

I used \(F=\mathbb F_2[\alpha]/(\alpha^{11}+\alpha^2+1)\), \(H=\langle\alpha^{89}\rangle\), and the 23 steps
\[
(x,p,z)\longmapsto(x+h,p+1,z+xh^2+ph^{256}),\qquad h\in H.
\]
For a quotient by the line \(\langle\lambda\rangle\), I identified \(z\) with \(z+\lambda\). Scaling by \(H\) and Frobenius reduce the lines to nine orbits with representatives \(\lambda=\alpha^r\). The \(r=0\) orbit has size 23; each other orbit has size 253.

The table gives the exact BFS counts. A histogram \((n_1,n_2,\ldots)\) means that \(n_j\) vertices in the first failing shell have exactly \(j\) neighbors in the preceding shell. Grouped representatives have identical histograms, listed **per representative**.

| Lift or quotient exponent \(r\) | First failing depth | Backward-neighbor histogram |
|---|---:|---:|
| \(5\) | 2 | \((504,1)\) |
| \(1,11,33\) | 3 | \((11120,6)\) |
| \(3\) | 3 | \((11096,18)\) |
| \(9,13,19\) | 3 | \((11108,12)\) |
| \(0\) | 4 | \((211662,15213,880,44)\) |
| Full lift | 4 | \((221628,10879,506)\) |

For an explicit certificate in the full lift, encode each field element by the integer whose bit \(j\) is its coefficient of \(\alpha^j\). The vertices \((2,0,2)\) and \((0,0,13)\) are both at distance four from the identity, but have respectively **one and two** neighbors at distance three. Thus \(c_4\) is not well-defined. The \(r=5\) orbit fails earlier because its 253 line parameters are exactly the 253 distinct commutators \((h+g)^3\) for unordered pairs of distinct steps.

This exhausts the proposed family. No graph reaches the cosine-score comparison, so the endpoint conjecture remains unresolved.
