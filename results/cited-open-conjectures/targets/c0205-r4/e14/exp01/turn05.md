REPORT:
No counterexample exists in the \((p,q,\ell,h)=(7,8,5,13)\) profile. Combined with the earlier profile exclusions in the supplied research log, this gives the finite conclusion: **no minimally strongly 3-connected digraph on 15 vertices avoids a vertex of indegree and outdegree 3.**

I regenerated all 5,388 heavy forests and 30,654 choices of the exceptional indegree-five head up to symmetry. Shore-size bounds left 52 forests and 160 head choices, representing 209 marked positions. The five light arcs remained unrestricted; no matching assumption was used.

In 102 of the 160 cases, at least one heavy arc had no admissible sole-crossing partition \((X,S,Y)\) with \(|S|=2\). In the remaining 58, every heavy arc had an individually admissible partition, but the partitions could not satisfy the required disjointness at shared heads and tails. A joint SAT encoding using one adjacency matrix confirmed UNSAT in all 58. Thus no adjacency reached the 121-deletion connectivity check.

This closes the proposed search at order 15. It does not settle the higher-\(k\) question or challenge the \(k=2\) theorem.
