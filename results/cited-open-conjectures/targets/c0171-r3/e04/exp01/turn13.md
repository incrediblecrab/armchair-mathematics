REPORT:

**No counterexample exists if the layer certificate is used as computed: it gives a computer-assisted proof of \(R\ge\mathrm{rad}\) for every non-excluded graph.** The key result is that \(Q-k<0\) for every positive excess \(k=n-2\mathrm{rad}\), with no bound on order, radius, or layer width. Since \(Q=n-2R\), the certified margin is \(R-\mathrm{rad}\ge 89/2000\) whenever \(k>0\).

| Excess tested | Four-layer width histories per budget | Fixed-point iteration | Certified upper bound on \(Q-k\) |
|---|---:|---:|---:|
| \(k=1\) | 16 | 5 | \(-174/1000\) |
| \(k=2\) | 81 | 5 | \(-269/1000\) |
| \(k\ge3\) | 83,521 | 9 | \(-89/1000\) |

**Why the templates cover actual graphs.** Choose an actual center \(c\), set \(r=\mathrm{rad}\), and write \(w_i=|L_i|\). No neighbor of \(c\) can be a first step on shortest paths to every vertex of an interior layer \(L_i\): that neighbor would be within \(r-1\) of every vertex, including those before \(L_i\). Thus \(w_i\ge2\) for \(0<i<r\). A two-vertex interior layer has no common parent other than the root. Moreover, if \(2\le i\le r-2\), its two vertices cannot be adjacent: a vertex two steps along a geodesic to one would be within \(i-1\) of both, within \(i+1\le r-1\) of every earlier vertex, and within \(r-1\) of every later vertex.

These facts bound the available parent, same-layer, and child neighbors of each vertex. They also require at least two distinct senders to the next interior layer, or one to the terminal layer. The excess is exactly
\[
k=(w_r-1)+\sum_{i=1}^{r-1}(w_i-2).
\]
For the two exact-budget runs, \(\Delta\le k+2\): extending a maximum-degree star gives a spanning tree with at least \(\Delta\) leaves, of which a diametral path can contain at most two.

**What was computed.** Charge each edge’s contribution to its lower-degree endpoint, so that
\[
q_v=\sum_{u\sim v}(d_v^{-1/2}-d_u^{-1/2})_+^2,\qquad
\sum_v q_v=Q.
\]
At integer scale \(S=1000\), a degree-\(d\) vertex facing a neighbor of degree at most \(h\) incurs at most \(G(d,h)/d\) scaled charge on that edge. For finite \(h>d\) the computation used
\[
G(d,h)=S+\left\lceil\frac{Sd-\lfloor\sqrt{4S^2dh}\rfloor}{h}\right\rceil;
\]
it used zero for \(h\le d\) and \(S\) for \(h=\infty\). Thus no floating-point comparison determined a rejection.

The turn-12 verifier reserves one parent for each nonroot nonleaf and one child for each required sender. It allows **every** remaining edge to use the largest eligible neighbor-degree cap, even if those choices cannot coexist. This makes its score an upper bound, not a realizability assumption. For \(k\ge3\), explicitly treating degrees through two left a positive upper bound, \(613/1000\); treating degree three explicitly as well made the bound negative.

**Why the finite computation covers unbounded width and radius.** The all-budget run used singleton widths \(2,\ldots,10\), the band \(11\!:\!16\), successive doubling bands through \(513\!:\!1024\), and a genuinely unbounded band \(w_i\ge1025\). The terminal layer also allows width one.

For the unbounded band \(B\), put \(x_i=\sqrt{w_i}\) and \(y_i=\max_{|j-i|\le2}\sqrt{w_j}\). Every neighbor of a vertex in \(L_i\) has degree at most \(3y_i^2\). Hence for \(i\in B\) each vertex saves at least \((2/\sqrt3-1/96)/y_i\) relative to unit charge. Each maximizing layer for \(y_i\) is itself in \(B\) and can serve at most five indices. Writing \(t\) for the mean of \(x_i\) on \(B\), Cauchy–Schwarz therefore gives
\[
\operatorname{mean}_{B}\frac{x_i^2}{y_i}
\;\ge\;\frac{t^2}{5t-128}
\;\ge\;\frac{512}{25}.
\]
The product exceeds \(23\). Thus subtracting 23 saved units per unbounded-band layer is valid **in aggregate**, without assuming an upper endpoint.

Each resulting layer score depends on five consecutive width bands. The backward recurrence keeps the last four, and takes the maximum of ending with the explicit boundary layers or appending another middle layer. Its entire integer table became entrywise unchanged at the iterations shown above. That fixed point covers arbitrarily many further layers—not merely the lengths visited before stabilization. Because every graph was bounded using layers from its **actual** center, no radius-preservation assumption or length reconstruction was needed.

Finally, **\(k=0\)** forces \(\Delta\le2\) and \(n=2r\). An even cycle has \(R=r=n/2\), and \(P_2\) also has equality. For every even path \(P_n\) with \(n\ge4\), the two \((1,2)\) edges and \(n-3\) edges of type \((2,2)\) give
\[
R-r=\sqrt2+\frac{n-3}{2}-\frac n2=\sqrt2-\frac32<0.
\]
These excluded paths are the only strict violations.
