REPORT:

The chain-shortening hypothesis holds. I exhausted \(b=1,2,3\) and found **no counterexample**. Together with the tree result and the \(b=0\) classification, this means any counterexample outside the even paths must be cyclic and satisfy \(n\ge 2\,\mathrm{rad}+4\). The general inequality remains open.

| \(b=n-2\,\mathrm{rad}\) | Reduced cyclic graphs, excluding pure cycles, up to isomorphism | Certified interval for the minimum cyclic \(R-\mathrm{rad}\) |
|---:|---:|---:|
| 1 | 16 | \((0.304530,\,0.304531)\) |
| 2 | 471 | \((0.627827,\,0.627828)\) |
| 3 | 12,587 | \((0.901666,\,0.901667)\) |

**Exact minimizers.** In each row, take a triangle, attach \(b\) leaves to one corner and one leaf to another. Each triangle vertex has eccentricity \(2\), and every leaf has eccentricity \(3\). Summing the contributions of the pendant and triangle edges gives the exact minimum
\[
\frac{b}{\sqrt{b+2}}+\frac1{\sqrt3}
+\frac1{\sqrt{3(b+2)}}+\frac1{\sqrt{2(b+2)}}+\frac1{\sqrt6}-2.
\]

**Why shortening works.** Take a BFS spanning tree rooted at a center of radius \(r\). If the edge being subdivided twice belongs to the tree, subdivide it there too. The leaves are unchanged, and distances between old leaves rise by at most two. The new spanning tree therefore has diameter at most \(2r+2\) and radius at most \(r+1\), *including the new vertices*. If the edge is not in the tree, attach one new vertex as a leaf at each endpoint; the old center reaches both within \(r+1\).

When one endpoint has degree two, double subdivision adds exactly \(1\) to \(R\). Reversing it on an ordinary chain of length at least \(4\), or a returning chain of length at least \(5\), preserves simplicity and the nonpath condition and increases neither \(R-\mathrm{rad}\) nor \(b\). Moreover, \(n-2R\) is invariant: if shortening lowers \(b\) by two, it lowers the gap by exactly one. Thus the table gives minima even **before** shortening: all three minima are below one, smaller-\(b\) cyclic gaps are nonnegative, and an odd pure cycle has gap \(1/2\).

**Why the enumeration is exhaustive.** Write \(L\) for the maximum number of spanning-tree leaves. A spanning-tree diameter path contains at least \(2\,\mathrm{rad}\) vertices and only two tree leaves, so \(L\le b+2\); extending a maximum-degree star gives \(\Delta\le L\). For a kernel bound, choose a maximal set of degree-at-least-three vertices pairwise at distance at least three. Their disjoint stars extend to one spanning tree, so there are at most \(L-2\) chosen centers. Their radius-two balls cover every degree-at-least-three vertex, giving at most \((L-2)(1+\Delta^2)\) such vertices.

I generated reduced kernels by cycle rank, allowing loops and parallel chains but requiring simple expansions. Deleting a nonbridge edge and then shortening gives a predecessor of lower rank with no larger \(b\). The reverse search therefore included attachment points *inside* chains, undoing shortening on split chains in every admissible length and parity; pure-cycle predecessors were handled separately. Rank 11 contained one graph and rank 12 was empty. Radii were computed by BFS, and radical sums were compared using rational bounds from integer square roots, not floating-point signs.
