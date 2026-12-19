REPORT:

**No counterexample.** The proposed rank-five family has a half-integral vertex for every \(t\ge2\), but its base Littlewood–Richardson coefficient is always **6**, not 3.

Take \(\lambda=(t+3,3,2,1,0)\), \(\mu=(t+2,t+1)\), and \(\nu=(2t+3,t+3,3,2,1)\). Let \(X_i\) count the ones through skew row \(i\). At the proposed vertex, the row counts of ones are \((t,\tfrac12,0,1,\tfrac12)\). They meet the row and content bounds, and the five ballot slacks are \((0,\tfrac12,0,0,\tfrac12)\). The tight equations
\[
X_3-X_2=0,\qquad X_2+X_3=2t+1,\qquad X_4-X_3=1
\]
have determinant \(-2\), certifying the vertex \((t+\tfrac12,t+\tfrac12,t+\tfrac32)\). At \(t=2\), exact tableau enumeration found 19 doubled lattice points but only 18 distinct sums of two base points. The unique missing point is \((5,5,7)\), twice this vertex.

For every \(t\ge2\), the paper’s Clebsch–Gordan rule gives the same stretching polynomial. The two \(V_{Mt}\) factors supply each even highest weight through \(2Mt\) once, covering every summand of \(V_M^{\otimes4}\) since \(2Mt\ge4M\). Each such summand has one zero-weight vector, so
\[
H(M)=[z^{2M}](1+z+\cdots+z^M)^4
=\binom{2M+3}{3}-4\binom{M+2}{3}
=\frac{(M+1)(2M^2+4M+3)}3.
\]
Thus the counts start \(6,19,44,85\), with cubic leading coefficient \(2/3\).

**Six is sharp for the proposed unbounded odd-split mechanism.** Every odd-sum strict-triangle triple is obtained from \((1,1,1)\) by pair increments. Each increment preserves all old summands because it preserves the lower Clebsch–Gordan endpoint and raises the upper endpoint by two. The minimal triple gives \(2V_1+V_3\); after one increment it gives \(2V_1+2V_3+V_5\). Pairing two minimal triples gives 5, and pairing any nonminimal triple with any admissible triple gives at least \(2\cdot2+2\cdot1=6\). This rules out this route to base coefficient three, not fractional vertices in general.
