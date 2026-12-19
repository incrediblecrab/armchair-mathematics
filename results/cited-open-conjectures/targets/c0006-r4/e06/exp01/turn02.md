REPORT:

**The 28-vertex counterexample is ruled out for every vertex order.** An avoiding colouring needs at least 153 red edges, but the exceptional-mask computation gives an upper bound of 152. Thus \(R_{\mathrm{ord}}(\mathrm{MC}_3,\mathrm{AP}_{12})\le 28\), consistent with the conjecture. This does not establish equality.

Label each blue edge by the maximum length \(r\) in edges of a left-first alternating traversal ending there. Avoidance gives \(1\le r\le10\). Two edges with the same label cannot share their terminal endpoint: the traversal ending on the farther edge extends along the nearer one. That endpoint has fixed rank among the \(r+1\) vertices, so there are at most \(28-r\) edges of label \(r\). Hence there are at most 225 blue edges and at least 153 red. Every red neighbourhood is a blue clique, so red degrees are at most 11 and their total deficit from 11 is at most \(28\cdot11-2\cdot153=2\).

Delete the \(h\le2\) deficient vertices. The remainder is nonbipartite because it has at least 26 vertices and independence number at most 11. Every vertex sees at most two vertices of a shortest odd cycle: three neighbours would leave an odd gap giving a shorter odd cycle. Its length therefore satisfies \(g(11-h)\le2(28-h)\), forcing \(g=5\). These five anchors had degree 11 before deletion. They receive 55 of 56 possible incidences, so exactly one vertex \(x\) sees one anchor; all others see two.

The enumeration found **685 labelled mask profiles** before choosing full-degree anchors, and just **five** afterward, identical up to renaming the anchors. Name them \(p_0,\ldots,p_4\) around the red cycle with \(x\) adjacent to \(p_0\); this imposes no vertex order. Type \(i\) sees \(p_{i-1},p_{i+1}\), with indices modulo five. The type sizes are \((5,5,6,6,5)\). Only consecutive types can have red edges, giving at most 146 red edges before accounting for \(x\).

The final count has a short arithmetic certificate. Write \(m_i\) for the number of red neighbours of \(x\) in type \(i\). Then \(m_1=m_4=0\) by triangle avoidance. Also \(m_2,m_3\ge1\): otherwise \(x\) completes a blue 12-clique with types \(2,4\) or \(1,3\), respectively. Triangle avoidance forbids all \(m_2m_3\) edges between those neighbours in types 2 and 3. Thus
\[
e_{\rm red}\le146+m_0+m_2+m_3-m_2m_3
=147+m_0-(m_2-1)(m_3-1)\le152,
\]
since \(m_0\le5\). Per anchor labelling, the computation rejected 20 of 180 neighbour-count vectors by degree, 55 by blue clique, and the remaining 105 by edge count. No compatible edge was assumed red, and no cyclic cut was fixed.
