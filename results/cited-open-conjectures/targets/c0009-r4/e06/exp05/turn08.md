REPORT:

**No counterexample exists in the adjacent-degree-nine branch at \((a,b,N)=(10,3,22)\).** Every triangle-free blue graph in this branch forces a red \(P_{10}^{\mathrm{alt}}\) in at least one of the two orientations, in every vertex order.

The search is exhaustive for this branch because adding triangle-safe blue edges only removes red copies. In any avoiding coloring, a blue neighborhood is a red clique of size at most nine, so the two degree-nine anchors retain their neighborhoods during saturation. Between their two nonets, an edge in the saturated graph is blue exactly when its endpoint masks on the four exceptional vertices are disjoint.

Enumerating all seven triangle-free graphs on the four exceptional vertices gave **3,276** saturated mask profiles after symmetry reduction and the edge, degree, and independence tests. These reduced to **604** nonisomorphic blue graphs: 450 with 91 edges, 115 with 92, 22 with 93, 16 with 94, and one with 97. Full-order backtracking and SAT excluded all 604. The final 280 graphs—207 with 91 edges and 73 with 92—were all UNSAT when both red orientations were forbidden. No timeout was counted as an exclusion.

This supports the conjectured value \(22\), but does not establish it. Any counterexample on \(K_{22}\) must have **six to nine degree-nine vertices, all pairwise blue-nonadjacent, and exactly 91 or 92 blue edges**: fewer than six cannot supply the required degree sum of 182, and ten pairwise blue-nonadjacent vertices already give a red \(K_{10}\).
