REPORT:

No counterexample. Up to core symmetry, there are exactly **3,794 cut-irreducible eligible profiles** in the requested ranges. Every one admits an **unscaled** \((2k+1:k)\)-coloring, so none can violate the fractional bound, even with nonuniform vertex weights.

| Core | Irreducible classes at \(k=4\) | At \(k=5\) | Remaining range |
|---|---:|---:|---|
| Octahedron | 5 | 0 | 0 at each \(k=6,\ldots,11\) |
| Pentagonal bipyramid | 3,763 | 26 | 0 at each \(k=6,\ldots,14\) |

I exhaustively enumerated profiles using integer cycle inequalities and tested every cut, including the empty cut. For every survivor, I checked terminal-mask LP feasibility by clearing denominators and verifying all constraints with integer arithmetic. A separate search found unscaled terminal masks and verified the coloring along **both** private paths of every edge, checking disjointness at each step. Thus, for any vertex weights of total \(W\) and maximum independent weight \(A\), summing over the color classes gives \(kW\le(2k+1)A\).

One reproducible \(k=5\) certificate: take rim \(0,1,2,3,4\) in cyclic order and hubs \(5,6\). On lexicographically sorted edges, smaller endpoint first, use labels \(p=(1,1,2,4,1,3,5,5,4,6,2,1,1,1,3)\). The terminal color masks in vertex order are \((155,409,920,47,31,31,103)\), with bit \(j\) denoting color \(j+1\). They extend along the paths of lengths \(2p_e\) and \(13-2p_e\), yielding an \((11:5)\)-coloring on 172 vertices.

**This route is exhausted for these two cores.** For \(k\ge m\), the stated cut-decomposition argument guarantees a reduction; below that threshold the table covers every \(k\ge4\). Together with the research log’s unscaled \(k=3\) exclusions, cut lifting rules out every eligible paired-path profile on either core at every \(k\ge4\). This supports the conjecture but does not settle it for other planar graphs.
