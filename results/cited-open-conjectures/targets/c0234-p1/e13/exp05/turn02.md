REPORT:
The fivefold lift works: \(g(D(45,11))=g(D(46,11))=50\). Neither parameter is a counterexample to Conjecture 1.

Over \(\mathbb F_{11}\), the prescribed orbit gives wrap \(h=3\) and half-word
\[
w=(1,10,4,3,2,\;6,1,9,5,10,\;10,1,7,8,9,\;5,1,5,9,8,\;7,3,6,2,3).
\]
Append \(w\) in the same order, multiplying its odd-indexed letters by \(4=3^{-1}\) and its even-indexed letters by \(3\), with indices starting at 1. The half-product satisfies \(B+3C=2X^{25}\) exactly; the full product is \(I\bmod X^{25}\).

For each \(k\), replaying the 50 letters from the zero edge, alternately incrementing \(l_0,r_0\) and solving (1) with the opposite endpoint fixed, returned **both endpoints to zero**. All 50 cyclic adjacencies satisfied (1), including the closing edge. There were 25 distinct vertices on each side and no cyclic backtracks. This certifies a 50-cycle in each graph; the paper’s lower bound \(g_{45}=g_{46}=50\) proves minimality.
