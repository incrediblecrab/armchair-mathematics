REPORT:

No counterexample. At \(k=3\), **any sequence of diameter exchanges followed by up to three \(C_{16}\) cavity fillings is ruled out for unit weights**, at every depth. A depth-\(d\) host has \(n=7d+2\) vertices and \(9d\) edges. By Lemma 1, an eligible graph with \(m\) edges has an odd-cycle edge cover of size at most \(\lfloor m/9\rfloor\). Removing one endpoint per cover edge leaves a bipartite graph, so
\[
\alpha\ge\left\lceil\frac{n-\lfloor m/9\rfloor}{2}\right\rceil.
\]
A filling with \(q\) noncrossing chords creates \(q+1\) faces of length at least four, so \(16+2q\ge4(q+1)\). It adds at most six chords after deleting one edge. Three fillings therefore leave \(m\le9d+15\), forcing \(\alpha\ge3d+1\); a violation needs \(\alpha\le3d\).

The exact traces showed why hitting only pre-deletion maximizers fails. At depths 4–10, **all 5,376 sampled single cavities** had post-deletion maximum \(3d+2\), and each retained an alternating boundary trace of value at least \(3d+1\). In **all 213,432 sampled face-disjoint pairs**, even adding every opposite-parity chord on both rims, crossings included, left an independent set of size at least \(3d+1\).

**Depth-8 punctures:** On 57 vertices, reaching \(\alpha\le24\) requires at least 81 edges. For deleted degrees 3, 4 and 5, the respective edge caps are 75, 80 and 80: the puncture has boundary length \(7t\), and an odd boundary requires at least one new face of length at least nine. This rules out every branch puncture before exchanges, consistent with all 3,335 computed cases. Indeed, the sharp recursion preserves \(\deg(v)+\#\{\text{degree-two neighbors of }v\}\le4\): increasing an old neighbor’s degree consumes a degree-two neighbor, and each endpoint of the new path has degree three with just one degree-two neighbor.

After exchanges, the three explicit punctures of degrees 6, 7 and 9 were also excluded. For degree 6, adding all individually admissible chords of the parity required for a winning fill still left \(\alpha=26\). For degrees 7 and 9, the exact trace and chord constraints were unsatisfiable at \(\alpha\le24\). In the degree-9 case only one or three odd disk faces were possible: all 63 single-corner marks and 32,274 of 39,711 three-corner choices already preserved a size-25 set; the remaining constraints excluded the rest.

The unit-weight cavity route is dead for the bounded fillings and original punctures above. Other high-degree punctures after exchanges remain unresolved. These results are consistent with Conjecture 1, not a proof of its fractional-coloring bound.
