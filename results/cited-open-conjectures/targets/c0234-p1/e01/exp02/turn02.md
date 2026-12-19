REPORT:

**The half-length-8 hypothesis is confirmed: \(g(D(11,q))=g(D(12,q))=16\) for every prime power \(q\ge4\).** Neither dimension can furnish a counterexample.

In odd characteristic, choose \(c\notin\{0,1,2\}\), put \(d=2-c\), and use cyclic weights \((1,-1,c,d,-1,1,x,y)\). Enumerating all matchings gives
\[
(M_1,M_2,M_3,M_4)=(2+x+y,\;2+x+y,\;0,\;-cx-dy).
\]
Thus \(M_3\) vanishes before choosing \(x,y\). Setting \(x=2d/(c-d)\) and \(y=-2c/(c-d)\) kills the other three sums. Since \(c-d=2(c-1)\), all \(q-3\) choices are valid and give \(P(X)=X^8\). In characteristic two, the all-one weights give integer matching counts \((8,20,16,2)\), again yielding \(P(X)=X^8\).

**Direct graph certificate:** Start at the zero edge of \(\Lambda_{12,q}\) and use the 16 alternating left/right color increments \((w,-w)\), where in odd characteristic
\[
w=\left(1,1,-1,-1/c,\;c/(c-2),\;-(c-2)/c,\;-c/(c-2),\;(c-1)/c\right),
\]
and in characteristic two \(w=(1,1,1,1,1,1,1,1)\). Reconstructing each next vertex by adjacency equation (1) returned the zero edge exactly, symbolically in \(c\) and separately modulo two. All increments are nonzero, including across closure, so the circuit is backtrackless. For example, \(q=7,c=3\) gives \(w=(1,1,6,2,3,2,4,3)\) and eight distinct vertices on each side.

Dropping coordinate 12 preserves adjacency and the nonzero color increments, giving a length-16 circuit for \(k=11\) as well. The paper’s lower bound is 16 in both dimensions, so these certificates establish equality, not just an upper bound.
