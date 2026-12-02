REPORT:
**No counterexample was found. All 7,495 edge-orbit representatives admitted a colouring with the subdivision vertex pinned to \(1_a\).** This rules out the three-copy construction for every specified base: copy the verified colouring onto all three fragments and give the hub \(1_b\). High-colour vertices in different fragments are then at distance at least four.

The exhaustive search covered all **621** connected simple cubic bases on at most 14 vertices, plus both Blanuša snarks. For base orders \(4,6,8,10,12,14\), the numbers of edge orbits tested were respectively \(1,3,14,91,706,6665\); the two snarks contributed \(6\) and \(9\). Every SAT witness was checked against shortest-path distances in the **subdivided** graph.

One reproducible order-14 example: join \(0\) to \(1,2,3\); join each \(i=1,\ldots,5\) to \(2i+2\) and \(2i+3\); and add the cycles \((6,7,8)\) and \((9,10,12,13,11)\). Subdivide \(01\) with vertex \(14\). In order \(1_a,1_b,2,3\), the classes are
\[
\{3,7,10,13,14\},\quad \{0,1,8,11,12\},\quad \{5,6,9\},\quad \{2,4\}.
\]
Their minimum pairwise distances are respectively \(2,2,3,4\). The rooted-obstruction hypothesis therefore fails throughout the tested range; the computation does not settle the general question.
