REPORT:

**No counterexample occurs in this family.** For every \(k,t\ge3\), retaining any \(z\) of the \(2k+1\) end arcs gives exactly
\[
U=z,\qquad J=2(2k+1-z),
\]
where \(U\) counts removable arcs and \(J\) counts vertices of degree pair \((k,k)\). Thus the joint-free graph has \(2k+1\) removable arcs, and its unique minimally strongly \(k\)-connected spanning subdigraph has \(4k+2\) joints.

**Exact computation.** I tested \(k=3\) at \(t=3,4,8,16\); \(k=4\) at \(t=3,5\); and \(k=5\) at \(t=3\). All 63,476 vertex-deletion checks on the graphs without end arcs passed. Every original arc had a verified blocker with *all* end arcs present, and all 3,584 choices of retained end arcs gave the stated joint count.

At \(k=t=3\), the full graph had 20 vertices and 70 arcs: ten vertices had \((d^-,d^+)=(3,4)\), and ten had \((4,3)\). Directly testing each single-arc deletion found exactly seven removable arcs. Numbering vertices from zero by layer, then bank \(A,B\), then increasing label, they were
\[
0\to5,\quad 1\to6,\quad 2\to7,\quad 3\to4,\quad
14\to17,\quad 15\to18,\quad 16\to19.
\]
Deleting all seven simultaneously still passed all 211 required vertex-deletion checks; the remaining 63 arcs were all critical, but 14 vertices were joints.

**Why the certificate extends to every length.** Without the end arcs, every matching on labels \(1,\ldots,k\) survives any \(k-1\) vertex deletions. If each surviving bank is strong, the matchings link the banks strongly: one can move between adjacent \(A\)-banks in either direction via a \(B\)-bank. A left bank can fail to be strong only when just two original labels survive there, exhausting the deletion budget. Layers \(2,\ldots,t\) are then intact and strong. For each surviving label \(j\), the route \(A_{2,j}\to B_{1,j}\to A_{1,j}\to B_{2,j}\) connects its port to those layers in both directions, and the other left bank is intact.

Even with every end arc restored, deleting the other \(k-1\) tails of a seam matching leaves the chosen seam arc as the sole crossing in its direction between the two layer intervals. Every other original arc has a tail of outdegree \(k\) or a head of indegree \(k\). Hence no original arc can be omitted, whereas every end arc can. Their endpoints are disjoint, and omitting one makes exactly its two endpoints joints.

The predicted heavy support is indeed a spanning path: at \(n=2kt+2\), the full graph has \(|A|-kn=n/2\), \(q=n/2-1\), and \(h=n-1\), with exactly \(n-2k-2\) critical heavy arcs. Increasing \(t\) makes the *fraction* of removable heavy arcs tend to zero, but never eliminates the last \(2k+1\). This rules out the proposed construction, not a counterexample elsewhere.
