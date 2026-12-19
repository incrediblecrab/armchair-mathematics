REPORT:

**No counterexample was found.** The pendant-arm reduction works, and it is stronger than the proposed parity cutoff: on any fixed cyclic 2-core, it suffices to test one leaf per selected support, with at most one leaf replaced by a two-edge arm. The only negative gap observed was \(\sqrt2-\tfrac32\), on excluded even-order paths.

Trimming one tip saves exactly \(1/2\) in \(R\) on an arm of length at least three. On a two-edge arm with support degree \(D\ge2\), it saves \(1/\sqrt2-(1-1/\sqrt2)/\sqrt D\ge1/2\). Trimming two distinct arms by one edge each, or one arm of length at least three by two edges, lowers the radius by at most one. Thus neither operation increases \(R-\mathrm{rad}\). At a deepest off-core branching vertex, a single-leaf arm with a sibling arm can then be deleted: the sibling and the parent preserve the eccentricities of all surviving vertices, while \(R\) decreases. Iteration gives the reduction above.

**Exact small-core result.** I checked 309,044 reduced profiles on all 583 cyclic 2-cores of order at most seven. At orders eight and nine, an exhaustive rank-\(\ge5\) search certified gap at least \(13/16\). Consequently the sharp minimum over **arbitrary pendant forests** on rank-\(\ge5\) cores of order at most nine is
\[
\frac4{\sqrt3}-\frac32>0.
\]
To attain it, start with \(K_4\), choose two disjoint edges, add one vertex adjacent to both ends of each chosen edge, and give each new vertex a private leaf. The edge-degree products \(3,12,16\) have multiplicities \(2,4,6\), respectively. The leaves are five apart, and a \(K_4\) vertex reaches everything within three steps, so \(\mathrm{rad}=3\) exactly.

**Long arms on unbounded cores.** For \(L\ge\max(2,\mathrm{ecc}_B(a))\), odd \(L+\mathrm{ecc}_B(a)\) gives the smaller gap. At cycle rank at least five, its exact minimum was \(-2+\sqrt2/2+\sqrt3+\sqrt6/6\) for rooted BFS layers of width at most two, and \((3\sqrt2-1)/4\) for \(|B|-1-\mathrm{ecc}_B(a)\le3\). Without either restriction, an exact geodesic edge-budget computation certified a positive long-arm gap for every \(3\le\Delta\le571\). At \(\Delta=572\) the budget fails for the degree pair \((30,572)\); that is a limitation of the bound, not a graph witness.

The evidence favors the statement. Increasing arm length is not a promising route to a first violation: any cyclic counterexample would already yield a reduced one on a 2-core of order at least ten, using only the short attachments above.
