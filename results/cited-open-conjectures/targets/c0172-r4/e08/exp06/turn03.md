REPORT:
No counterexample. All **65,136** rim-triple/marking pairs admit a coloring satisfying Conjecture 1.4. The minimum was **5,232 extendable core colorings** with vertex 17 pinned to `00`, not counting multiple extensions at face centers. This rules out the proposed family, not a counterexample elsewhere.

The eight consecutive rim triples form one symmetry orbit. For each triple, enumerating all \(2^{17}\) protected sets containing vertex 4 gave **8,142 distinct markings**. I recomputed the actual untouched vertices for each marking without the U-filter. The exact Walsh count used the marked face triples and the untouched vertices’ open neighborhoods. The minimum occurred exactly once per rim triple: all 24 eligible faces were marked. The minimum rose to 11,952 with two actual untouched vertices and to 36,174 with three; the unmarked count was 161,815,740.

**Rebuildable minimizer:** In graph6 parent ``QhfBKWFAWD`B?bA@b?GCFK_Nw??`` (zero-based labels), retain exactly the edges from vertex 4 to \(0,7,9\) among its incident edges. Stellate every bounded face not containing 4. Only vertex 4 is untouched. The binary indicator had support size 600; direct enumeration independently found exactly **5,232** ordered pairs \(a,b\) with \(a,b,a\mathbin{\mathrm{XOR}}b\) all in that support.

A witness on vertices 0–17 in order is `321201302102101200`. Give each face center the unique color missing from its three corners. In the resulting 42-vertex graph, **41 vertices see three colors and one sees four**.
