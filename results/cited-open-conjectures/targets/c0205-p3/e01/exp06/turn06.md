REPORT:

**No counterexample was found.** At \(k=3,r=4\), the obstruction was arc minimality, not connectivity: of 14,268 routing representatives, 4,698 were strongly 3-connected. Among those, 4,536 had **zero** critical heavy arcs per module and 162 had **one**. All seven would have to be critical.

The intact verdict and all seven deleted-arc endpoint flows agreed tuple by tuple at \(m=4\) and \(m=5\). Larger multiplicities cannot change the verdict: with at most two terminal-containing copies marked, every capacity contributed by the remaining copies is already at least three at \(m=5\), so increasing it cannot affect a cut of size below three.

**Rebuildable near miss.** Use three shared ports \(p_0,p_1,p_2\) and four identical modules. Each module has vertices \(a_0,\ldots,a_3,b_0,\ldots,b_3\). Within each layer include every ordered arc between distinct vertices, except \(a_0a_1,a_0a_2,a_0a_3\) and \(b_0b_1,b_1b_0,b_2b_0\). Add \(p_i\to a_{i+1}\) and \(b_i\to p_i\) for \(0\le i<3\). The seven \(a_i\to b_j\) arcs have index pairs
\[
(0,0),(0,1),(0,2),(0,3),(1,0),(2,0),(3,1).
\]
There are no other arcs.

This graph has 35 vertices and 124 arcs. Its \((d^-,d^+)\) pairs are \(16\times(3,4)\), \(16\times(4,3)\), and \(3\times(4,4)\). All **631** vertex-deletion sets of size at most two left it strongly connected. In a fixed module, deleting \(a_3\to b_1\) made \(\{a_0,b_0\}\) a separator. But deleting \(a_0\to b_0\) still passed all 631 checks. Three internally disjoint detours certify why:
\[
a_0\to b_1\to p_1\to a_2\to b_0,\qquad
a_0\to b_2\to p_2\to a_3\to a_1\to b_0,\qquad
a_0\to b_3\to b_0.
\]

Increasing the module size did not rescue the hypothesis. At \(k=4,r=5\), every one of 58,081 local templates had a redundant heavy arc witnessed by four disjoint detours without using any port. At \(k=3,r=5,6\), the necessary separator and degree constraints were unsatisfiable for all 162 and 1,168 heavy-forest classes, respectively. **The routing construction is ruled out at the tested parameters; the general \(k\ge3\) question is not settled by these computations.**
