REPORT:
**The proposed bounded-treewidth cover is impossible, even before adding the sparse tests.** For every \(q\ge1\), \(k\ge0\), and \(L\ge1\), there is a finite \(25\)-doubling planar grid such that no \(q\) subsets covering its vertices can all have squared-chart routing graphs of treewidth at most \(k\) and routing stretch at most \(L\). This rules out the line of attack, not \(P\): the obstructing grids embed isometrically in \(\mathbb R^2\). Neither Lean goal is proved.

**Routing forces short paths in the source metric.** Suppose a chart satisfies \(d(x,y)\le\|u(x)-u(y)\|^2\le Ld(x,y)\). For a missing routing edge \(xy\), a third chart site in its closed diameter ball gives
\[
\|u(x)-u(z)\|^2+\|u(z)-u(y)\|^2\le\|u(x)-u(y)\|^2.
\]
Both summands are positive, so both chords are strictly shorter. Induction over the finitely many chord lengths gives a route whose sum of squared chart chords is at most \(\|u(x)-u(y)\|^2\). Thus, weighting edges by their **source distances**, every pair has a path of length at most \(Ld(x,y)\). Only this consequence is needed below.

**A cover forces a mesh in one subset.** Put \(h=\lceil6L+2\rceil\), \(t=1+(k+1)h\), and \(N=t^q\). Take \(X=\{0,\ldots,N-1\}^2\) in the first two coordinates of `RealL2`. It is \(25\)-doubling: a maximal \(r/2\)-separated set in any open \(r\)-ball covers it by open half-radius balls, and the disjoint planar open \(r/4\)-disks about its sites fit inside a disk of radius \(5r/4\).

Color each vertex by one covering subset containing it. Subdivide the grid into \(t\times t\) equal square cells. If every cell meets color 1, stop; otherwise descend into a cell missing color 1 and repeat for color 2. Failure at all \(q\) steps would leave a singleton missing every color. Hence some subset contains representatives \(p_{ij}\), one in every cell of a \(t\times t\) array of cells of side \(s\).

**Short paths force large treewidth.** Horizontally or vertically adjacent representatives have distance at most \(\sqrt5\,s<3s\). In each row \(i\), join consecutive representatives by routing paths of length less than \(3Ls\), forming a connected subgraph \(H_i\). Every vertex of \(H_i\) lies in the row’s horizontal strip enlarged by \(3Ls\) on either side: its distance from the starting representative of its path is bounded by the path length. Construct \(V_j\) for columns likewise.

Select rows and columns with indices \(0,h,\ldots,(k+1)h\). The \(k+2\) selected \(H_i\) are pairwise disjoint since \(h>1+6L\); so are the selected \(V_j\). Yet \(H_i\cap V_j\) contains \(p_{ij}\). Thus the connected crosses \(H_i\cup V_j\) pairwise intersect, and no \(k+1\) vertices hit all of them: such a set misses both some selected row and some selected column, hence misses their cross.

In a tree decomposition, the bags meeting a connected subgraph form a subtree, since the bags containing each vertex are connected and adjacent vertices share a bag. The subtrees for the crosses pairwise intersect, so they have a common node by the Helly property for subtrees. Its bag hits every cross and therefore has size at least \(k+2\). This contradicts width \(k\).

**Why this applies to sparse tests.** Any tests whose stretch bounds alone imply the stated global \(3/4\) lower bound must touch every grid vertex: otherwise fix every other vertex and send the untested vertex to a neighbor. All test distances remain exact. Consequently, subsets covering the tests cover the vertices, and the obstruction applies.

Even if transfer presupposes a global Lipschitz bound \(L>1\), omitting vertices does not rescue the method. Start with side \(m t^q\), where \(m=2\lceil1/(L-1)\rceil+5\), and run the same descent on test endpoints. Failure now leaves a test-free square of side \(m\). Choose adjacent central vertices \(v,w\), fix \(w\) and every test endpoint, and send \(v\) to \(w\). This partial map is \(L\)-Lipschitz: every test endpoint \(z\) has \(d(v,z)\ge1/(L-1)\), so \(d(w,z)\le d(v,z)+1\le Ld(v,z)\). Kirszbraun extends it to the grid, preserving every test distance while collapsing \(vw\). Thus transfer again forces the mesh, and adding test edges cannot reduce its treewidth.
