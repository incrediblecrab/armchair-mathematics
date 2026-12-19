REPORT:

**Both capacity profiles are ruled out.** Every 58-term sequence on 15 Boolean sites in \(C_5^7\) with capacities \((2,4,\ldots,4)\) or \((3,3,4,\ldots,4)\) has \(N_{30}>0\). The certificate does not require the sites to be Boolean. This excludes the proposed family at \(k=\lceil29/5\rceil=6\), but does not settle the conjecture.

Designate 13 capacity-four sites as *full*, leaving two exceptional sites of capacities \((a,b)=(4,2)\) or \((3,3)\). Let \(d\) be the affine rank of the full sites. Choose \(d\) independent differences of full-site pairs, maximizing the number of endpoints used. If two pairs share \(z\) and a site \(w\) is unused, then
\[
2(x-z)\wedge(y-z)
=(x-w)\wedge(y-z)+(y-w)\wedge(z-x)+(z-w)\wedge(x-y).
\]
Wedging with the other \(d-2\) differences shows that some right-hand pairing preserves independence: the left side is nonzero modulo five. That pairing uses one more endpoint. Thus for \(d\le6\) we obtain \(d\) disjoint pairs; for \(d=7\) we obtain five disjoint pairs and two edges sharing one endpoint.

Taking four terms per disjoint pair realizes an entire coset of the span of its differences: from a pair \(u,v\) its contribution is \(4u+t(v-u)\), \(0\le t\le4\). For \(d\le5\), translate a full site to zero and take the remaining \(30-4d\) terms arbitrarily from the unused full sites; their capacity is \(4(13-2d)\ge30-4d\). The pairs can then cancel the sum.

For \(d=6\), quotient by the six pair differences and translate the remaining full site to zero. We need six terms of quotient sum zero from sites \(0,A,B\) with capacities \(4,a,b\). For \(d=7\), quotient by the five disjoint pair differences. The remaining full triple is affinely independent in the quotient plane, so normalize it to \(0,e_1,e_2\). We need ten terms from \(0,e_1,e_2,A,B\) attaining the negative of the pairs’ fixed quotient sum. I checked **every** target in this case.

| Quotient check | \((a,b)\) | Placement–target checks | Missing targets | Minimum indexed count |
|---|---:|---:|---:|---:|
| Line, 6 terms | (4,2) | 25 | 0 | 1 |
| Line, 6 terms | (3,3) | 25 | 0 | 7 |
| Plane, 10 terms | (4,2) | 15,625 | 0 | 1 |
| Plane, 10 terms | (3,3) | 8,125 | 0 | 1 |

Each entry counts the residual subsequences exactly: enumerate \(0\le v_i\le m_i\) of the stated length and target sum, weighting each by \(\prod_i\binom{m_i}{v_i}\). The checks include coincident quotient positions, with \(A,B\) unordered only when their capacities agree. Every positive residual count lifts to a 30-term zero sum. In particular, the 16 collision-free candidates among the 800 initially tested were not avoiders; the quotient certificate rules out the untested supports as well.
