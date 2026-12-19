REPORT:

**No counterexample.** All **19,291 legal labeled completions** of `OqMB?KO?G@?A?B?@?AO?B` admit an \((8:3)\)-coloring. The search covered all 728 triples of disjoint deleted edges and all 45 assignments of endpoint pairs and path lengths per triple, filtering for planarity and triangle-freeness.

For **each deletion triple**, one host distribution worked for **every** legal re-pairing. Its certificate assigns three of eight colors to each vertex, with disjoint colors across edges. Every short pair shares at least one color, leaving at least three colors for its internal vertex. Every long pair shares at most two, so the two endpoint complements contain at least six colors in union and admit disjoint triples for the two internal vertices. Choosing a uniform color therefore samples an independent set with every marginal exactly \(3/8\).

The exact LPs found **no equality caused only by combining paths**. Of the legal completions, 19,134 admitted strict inequalities on all three overlaps. In the remaining 157, equality was already forced for one short path in 88 cases, one long path in 68, and both short paths individually in one. All these equalities had five-cycle witnesses.

**Explicit sharp example.** Delete \((0,1),(3,8),(10,12)\) from the stated core and insert paths \(3-16-10,\ 8-17-12,\ 0-18-19-1\). In vertex order \(0,\ldots,19\), the eight-color masks are:

`[7,28,56,35,196,200,193,22,74,145,21,100,19,11,44,208,200,164,56,67]`

This completion has **\(\chi_f=8/3\) exactly**. The cycle \(9-11-13-15-14-9\) contributes at most two vertices to an independent set. If both 8 and 12 are selected, only the adjacent cycle vertices 13 and 15 remain available, and 17 is excluded. Otherwise at most one of \(8,12,17\) is selected. Thus these eight vertices contribute at most three in total, attained by \(\{17,9,13\}\). Their indicator weight gives \(8\alpha_w=24=3w(V)\): equality, not the strict gap needed for a counterexample.

The chorded-cycle searches were narrower. At \((24,9)\), rotation by eight with at least four free vertices yielded one dihedral host class and no drawable nonedge pair. At \((29,11)\), no host symmetric under cyclic reflection admitted two disjoint, jointly drawable nonedges exchanged by that reflection. The proposed obstruction is ruled out on the specified core; the unrestricted chorded-cycle case and the general fractional conjecture are not settled.
