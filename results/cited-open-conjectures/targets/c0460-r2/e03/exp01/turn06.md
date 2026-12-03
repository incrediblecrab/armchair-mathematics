REPORT:

No counterexample. Using the leafless rank-51 result from the research log, the reduction and exact computation exclude **every connected simple graph with leaves and cycle rank \(k=m-n+1\le51\)**. A counterexample, if one exists, must therefore have cycle rank at least 52. The general inequality remains unresolved.

The reduction preserves a violation. Write \(D\) for diameter and \(r\) for radius. If an attached tree at \(a\) has height \(H>D/2\), the greatest distance from \(a\) outside that tree is at most \(D-H<H\). Replace the outside by a path of that length. The resulting tree has diameter at most \(D\) and a center on the original tree side: every vertex on the replacement path beyond \(a\) has larger eccentricity than \(a\). That center has the same eccentricity in the original graph, giving \(r\le\lceil D/2\rceil\), contrary to the necessary condition \(2r-D\ge3\).

Thus every attached tree has height below \(r\). Retaining one deepest path per root preserves every core eccentricity and the radius: each root still has a witness at distance at least \(r\) outside its own tree, and its tail vertices are even farther from that witness. Pruning leaves decreases \(R\). Shortening a tail by two while leaving it nonempty decreases \(R\) by at least one and radius by at most one.

**The five-mark bound strengthens to three.** If the maximum remaining tail length is \(h\), failure requires \(R(G)-R(C)<h\). A length-one tail at a degree-two core root costs at least \(b=(1+\sqrt2)/\sqrt3-1\); using length two instead costs an additional \(>1/2\) at any root. Thus \(3b>1\) permits at most two marked degree-two roots when \(h=1\), and \(4b+1/2>2\) permits at most three when \(h=2\).

The requested enumeration used the looser five-mark limit. With \(S=n-2R\), failure requires \(S>n+2-2r\ge\Delta\).

| Cycle rank | Kernels | Reduced assignments with tails, counting multiplicity | Exact maximum \(S\) | Survivors |
|---|---:|---:|---|---:|
| 2 | 3 | 79,716,780 | \(20-3\sqrt2-\tfrac{10}{3}(\sqrt3+\sqrt6)<2\) | 0 |
| 3 | 15 | 513,775,343,320 | \(25-6\sqrt2-\tfrac{10}{3}(\sqrt3+\sqrt6)<3\) | 0 |

For higher ranks, the decisive refinement was to count **both** protected leaves and vertices missed by a diameter path in the *same* spanning tree. On the branch and marked vertices, let the direct corridors have edge count \(e\), forest rank \(f\), and maximum degree \(g\). Extend a direct spanning forest containing a \(g\)-edge star. The \(k-e+f\) omitted subdivided corridors each supply a distinct leaf, as does each of the \(t\) tails. A tree path uses at most two of these leaves and misses at least \((g-2)_+\) star neighbors distinct from them. Hence
\[
n+2-2r\ \ge\ k-e+f+t+(g-2)_+.
\]

Combining this with the core-star and tail-cost bounds left one of 1,467 refined cases inconclusive: \(k=51,\ \Delta=6,\ h=1,\ g\le4\). Splitting it into \(g\le2,\ g=3,\ g=4\) gave certified upper bounds on \(S-(n+2-2r)\) of \(-1702485473/10^8,\ -17105788/10^8,\ -34969064/10^8\), respectively. All are negative. Numerical optimization only proposed weights; integer arithmetic with outward square-root bounds certified the exclusions.
