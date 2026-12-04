REPORT:
**The exact maximum in the stated horizontal-stack family is \(3\).** No choice of \(w\in[0,1)^2\) and \(1/2\le h\le8/3\) gives a counterexample. This rules out the family, not a counterexample among other full-rank lattices.

The certificate has two parts. By \(w\mapsto-w\bmod\mathbb Z^2\), it suffices to take \(w_1\le1/2\). Outside the box
\[
[16/38,18/38]\times[10/38,12/38]\times[5/6,7/6],
\]
integer interval bounds on the primal and dual lengths certified a product of at most \(1082/361=3-1/361\). The unresolved exterior box counts after successive refinements were \(26,10,4,1,0\). Inside the box, seven primal vectors and three dual vectors gave piecewise-affine upper bounds \(p\ge P\) and \(q\ge Q\). Across their 35 nonempty common cells, the exact maximum of \(pq-3h\) was **zero**. Checking edges suffices: on any face of dimension at least two, a line holding \(p\) fixed makes \(pq-3h\) affine, so a maximum can be moved to the boundary. The computation checked all 946 vertex pairs, including four interior quadratic maxima.

Equality is not isolated. The requested control \(w=(21/38,27/38), h=1\) gave systoles \(6\) and \(1/2\). More generally, take periods \((7,-1,0),(3,5,0),(4+s,1+s,1-s)\). For every \(0\le s\le1/20\), exact vector enumeration gives systoles \(6(1-s)\) and \(1/[2(1-s)]\). At \(s=1/20\) these are \(57/10\) and \(10/19\); immediately beyond that endpoint, shorter dual vectors break equality rather than produce a violation.
