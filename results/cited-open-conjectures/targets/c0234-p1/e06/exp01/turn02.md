REPORT:
**The proposed word certifies \(g(D(22,7))=g(D(21,7))=26\).** Neither pair is a counterexample to Conjecture 1.

Start at the all-zero edge of \(\Lambda_{22,7}\). Read these increments left to right, alternating between \(l_0\) and \(r_0\), starting with \(l_0\). The bar marks the midpoint; the alternation continues across it.

`3 4 2 5 1 2 5 5 5 3 1 2 4 | 5 1 1 3 4 4 6 3 6 6 4 4 2`

After each increment, hold the opposite endpoint fixed and solve (1) modulo 7 in increasing coordinate order, setting \(l_1=l_2\) immediately after computing \(l_2\) on each left move. Both endpoints returned to zero. The resulting circuit had 13 distinct left vertices, 13 distinct right vertices, and no cyclic backtracks. All \(26\cdot21=546\) adjacency equations held, including on the closing edge. Replaying at \(k=21\) gave the same distinct-vertex counts and zero failures among all \(26\cdot20=520\) equations.

The shear calculation independently gave \(B+2C=X^{13}\) exactly for the first half and the identity modulo \(X^{13}\) for the full product. The paper’s lower bound is \(22+4=21+5=26\), so the verified cycles attain it in both dimensions. This confirms equality for these parameters, not in general.
