REPORT:
**The proposed word certifies \(g(D(28,7))=g(D(27,7))=32\).** Neither pair is a counterexample: the word gives a simple 32-cycle in each graph, and the paper’s lower bound is \(28+4=27+5=32\).

To reproduce the cycle, start at the zero edge over \(\mathbb F_7\) and use the increments \((w,-w)\), with the negative half in the **same order**, where
\[
w=(1,5,1,5,6,3,2,1,6,2,3,4,5,1,5,2).
\]
Alternately increment \(l_0\) and \(r_0\), holding the opposite endpoint fixed. Solve (1) in increasing coordinate order, setting \(l_1=l_2\) as soon as \(l_2\) is computed. In both dimensions, immediately before the last pair the endpoints are \(L=(5,3,3,6,0,\ldots,0)\) and \(R=(2,0,\ldots,0)\). The final increments \((-5,-2)\) return both endpoints to zero.

| \(k\) | Distinct part-labelled vertices | Cyclic backtracks | Failed equations (1), including closing edge |
|---:|---:|---:|---:|
| 28 | 32 | 0 | 0 of 864 |
| 27 | 32 | 0 | 0 of 832 |

The independent 16-shear multiplication also gives exactly \(D=1+Y+3Y^2+4Y^3+6Y^4+4Y^5+3Y^6+Y^7\) and \(A-D=2Y^8=2X^{16}\), where \(Y=X^2\). The construction hypothesis is confirmed; no exhaustive search at \((28,7)\) is needed. The general conjecture remains unresolved.
