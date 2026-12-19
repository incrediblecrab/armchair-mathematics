REPORT:

**The eight-face disk hypothesis holds.** All **9,410,282** admissible disk orbits extended all three aligned extreme rim laws. Every extension had an exact \((7:3)\)-coloring certificate: **28,230,846 certificates checked, zero failures**. No counterexample to Conjecture 1 was found.

The enumeration rooted the four-cycle at a directed edge and removed its incident 9-face. Between successive contacts with the rim, that face either shares a rim edge or cuts off a smaller disk. Recursing over these gaps gave 155,695,544 rooted expansions before filtering and **75,110,530** after rejecting duplicate edges and odd cycles shorter than nine. Quotienting by rim rotations and reflections gave the orbit count above. Degree-two paths were suppressed only after enumeration, retaining all four rim vertices and every parallel path.

For each orbit, the rim triples were fixed in cyclic order to `123,456,123,456`, then tested again with the third triple changed to `127`, and separately with the fourth changed to `457`. For every law, the solver reconstructed triples on **all 31 vertices** and verified disjointness on **all 38 edges**. Choosing one of the seven colors uniformly therefore gives the prescribed rim law and marginal \(3/7\) at every vertex. These integral witnesses certify endpoint-LP feasibility directly; no convex-hull interpolation or numerical tolerance was needed.

Convex mixing now covers every feasible four-rim law at marginal \(3/7\), so an \((8,4)\) region can be deleted and restored in the least-obstruction argument. Combined with the earlier reductions in the research log, this gives \(9-d\le r/2\) in every region and extends the **\(k=3\) exclusion from 30 to 36 faces**. The unrestricted conjecture remains unresolved.
