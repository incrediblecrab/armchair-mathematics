REPORT:

**The protected 4-cycle hypothesis is ruled out for \(k=3\) and \((r,s,p,\ell,h)=(8,8,1,2,14)\).** Of 72,776 marked forest classes satisfying the degree bounds, 71,842 failed the witness-spending bound. In the remaining 934, at most **10 of the 13** heavy edges admitted individual witnesses—even allowing different mixed blocks for different edges. Thus no common pair of blocks can produce a counterexample.

I included the protected entry before computing neighborhoods. The five low columns without a low-low entry must expand to all eight high rows, and conversely, so every high-high degree is at most four. A heavy-edge witness needs a unique-crossing rectangle of size sum 13. If both sides contain low vertices, expansion on the two low subsets bounds the sum by \(8+8-2\cdot3+2=12\). If both sides are entirely high, the three omitted high vertices must cover the other 13 high-high entries, but can cover at most 12. Hence exactly one side is entirely high.

That side has size \(a\in\{3,4,5\}\): a singleton is not tight, two degree-five vertices in a tight pair have identical neighborhoods, and a missed low support needs at least three high vertices outside the side. The two endpoints therefore spend \(12-a\) and \(a-1\) nonneighbors. I tested these charges on each tree against the budget of ten per vertex, using disjointness at shared endpoints. This left 934 classes in 54 marked-tree shards.

For each remaining edge \(xy\) and proposed all-high side \(U\) containing \(x\), I tested mixed-block feasibility by integral flow with support sizes \(3,3,4,4,4,4,4\). Tightness requires \(U\) to meet exactly \(|U|+3-|N_{\rm high}(U)|\) low supports; expansion requires \(U-\{x\}\) still to meet every one of them. I tested both orientations. Only two classes reached ten individually supported edges, and only four supported all three unprotected edges of the 4-cycle individually.

No class reached the low-low bijection or contraction stage. This excludes the specified family, not the general \(k\ge3\) counterexample.
