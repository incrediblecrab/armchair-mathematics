REPORT:
**No counterexample exists in the proposed family.** For all four toggle pairs and every integer \(a,b,c\ge2\), the gamma quartic has four simple negative zeros, so the dual Chow polynomial has eight simple negative zeros. This rules out the nested-exception hypothesis, not a counterexample elsewhere.

**Exact certificate.** I computed \(H^*=(B^{-1}Z)_{\hat0\hat1}\), with \(B_d=(-1)^d(1+x+\cdots+x^d)\) and \(Z_d=(-x)^d\), on the grid \(\{2,3,4,5\}^3\). Flats were grouped by whether they contain zero, one, or all copies of each label; in summing over superflats, a zero-to-one transition has multiplicity equal to the label’s copy count. Independent flag counts using Theorem 4.9 agreed at \((2,2,2)\) and at the off-grid point \((6,2,4)\) for every toggle pair.

A flag distinguishes at most one copy per label, so its multiplicity has degree at most three in each block parameter. Thus the grid determines the gamma polynomial \(G(t)\) for the entire family. For each toggle pair, let \(A_{ijk}(t)=\Delta_a^i\Delta_b^j\Delta_c^kG(2,2,2;t)\), with \(0\le i,j,k\le3\). Only \(A_{333}\) vanished. For **each** toggle pair, the componentwise minima over its 63 nonzero rows \(A\) were
\[
\begin{array}{c|rrrrr}
 & [t^4]A & -A(-1) & 4^4A(-1/4) & -32^4A(-1/32) & A(0)\\ \hline
\min &299160&657504&3100248&742339944&216
\end{array}
\]
The Newton weights \(\binom{a-2}{i}\binom{b-2}{j}\binom{c-2}{k}\) are nonnegative, and the baseline weight is one. Hence \(G\) has signs \(+,-,+,-,+\) at \(-\infty,-1,-1/4,-1/32,0\). Each intervening interval contains one root, exhausting the quartic. Each root \(t<0\) gives two distinct negative reciprocal roots of \(H^*(x)\) via \(tx^2+(2t-1)x+t=0\).

**The exceptions genuinely interact.** With both active, the copies over \(789\) form a rank-five flat inside the rank-eight flat over \(456789\). At \((2,2,2)\), the gamma coefficients in ascending order are \((21641,6660500,112636106,255102075,47002236)\), and the mixed toggle difference \(G_{11}-G_{10}-G_{01}+G_{00}\) has coefficients \((8,3652,73218,185157,37188)\). The interaction is nonzero, but it does not break the common root separation.
