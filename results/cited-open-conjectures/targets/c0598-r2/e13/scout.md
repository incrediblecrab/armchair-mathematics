**I know of no pre-paper finite counterexample. The proposed order-23 slice can be excluded for all three excess values** under the stated degree-seven cap. The exclusion uses one more forced edge than the cross-edge test in the question. It is a direct deduction, not a result I recall from the literature.

**1. Footprint slice.** Call a petal *minimal* if its footprint is one of the three antipodal pairs of the induced \(C_6\). Let \(e\) be the empty-footprint petal on \(g\)'s side. If a minimal petal \(p\) sees \(x_i,x_{i+3}\), then \(ep\) is forced: otherwise
\[
e,\ g,\ p,\ x_i,\ x_{i+1},\ x_{i+2}
\]
is an induced \(P_6\). The same holds on \(h\)'s side. Thus each minimal petal already has four neighbors: its root, its empty petal, and two cycle vertices. It can have **at most three** opposite-side neighbors, yet the cross-edge rule forces adjacency to every opposite minimal petal of a different type.

There are at least ten minimal petals in total and at least four on each side, since the total excess is at most two. Consequently every type used on either side occurs on both: a petal of a type missing opposite would have at least four forced cross-edges. Now there are only two cases:

- **All three types occur.** Take a side with \(s\ge5\) minimal petals. For each type \(i\), an opposite petal of type \(i\) forces the number on this side *outside* type \(i\) to be at most three. Summing over the three types gives \(2s\le9\), a contradiction.
- **At most two types occur.** Each type accommodates at most five minimal petals across both sides, since each of its cycle vertices already has two cycle neighbors. Accommodating ten therefore requires exactly two full types. Their four cycle vertices are saturated. The two remaining nonempty petals each need at least three cycle vertices, but only two are available.

So no completion or game solve is needed for this slice. Relevant prior structural work is van ’t Hof and Paulusma’s characterization of connected \(P_6\)-free graphs via a dominating induced \(C_6\) or a dominating complete bipartite subgraph. It does **not** imply that the particular cycle chosen here dominates.

**2. Skew-line masks.** The classical family is the binary \(q\)-Kneser graph, the complement of the Grassmann graph on two-dimensional subspaces. Spreads and transversals in Hirschfeld’s *Finite Projective Spaces of Three Dimensions* are useful for the local search. In particular, fix the first two skew lines as coordinate spaces \(U,W\) in \(U\oplus W\). Their common transversals form an explicit \(3\times3\) grid: they are \(\langle u,w\rangle\) for \(0\ne u\in U,\ 0\ne w\in W\). Two grid lines are skew exactly when **both** coordinates differ. This gives a nine-choice domain for each of path lines 4, 5, and 6. For mask symmetry, Frobenius \((x,b)\mapsto(x^2,b)\) normalizes the specified cyclic action, so it permutes whole orbit masks and preserves both tests.

**3. Chorded seed.** The seed is the **Holt graph**. Aigner and Fromme’s classical bound \(c(G)\ge\delta(G)\) for graphs of girth at least five certifies its four-cop lower bound. It also suggests Robertson’s 19-vertex \((4,5)\)-cage as a smaller independent chord-search seed. In the unedited Holt graph, layers 0 and 1 induce a \(C_{18}\); in particular \((0,0),(1,1),(2,0),(3,1),(4,0),(5,1)\) is an explicit induced \(P_6\) with which to initialize the witness cache. Neither the girth certificate nor that path should be presumed to survive an edit.

For the two unexcluded families, the classical finite reachability-game computation is the appropriate exact test; Bonato and Nowakowski’s *The Game of Cops and Robbers on Graphs* is a pre-paper reference. If reducing by symmetry, quotient the **joint state** \((C,r)\), not the cop multiset and robber vertex independently: their relative position determines the legal escape replies. I have no verified winning robber relation for either family.
