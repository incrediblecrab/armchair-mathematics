REPORT:
**No counterexample. The 11-type search is exhausted for clique number four:** every independent-bag blow-up of a template on at most 11 types satisfies \(s^+/n^2\le 9/16\) when \(\omega=4\), for arbitrary positive bag sizes. This includes deleting any collection of whole template joins that leaves clique number four. It does not settle (3) for larger templates.

The proposed clipping condition is **valid but not sufficient by itself**. Write \(g=3/4\) and \(F=s^+/n^2\). At a full-support maximizer, the coordinate spectral-measure bound gives
\[
d_i\ge \frac{F}{1-x_iF/g^2}.
\]
Thus \(F>g^2\) would force \((1-x_i)d_i>9/16\) and \(x_i<1/4\) at every occupied type. All 83 hard 11-type templates nevertheless admitted rational weights passing the strict clip. The PSD certificates, not clipping alone, excluded a violation.

| Types | Saturated templates failing both budget partitions | Exact certificates replayed | Worst certificate margin |
|---:|---:|---:|---:|
| 9 | 1 | 1 | \(-37/1024\) |
| 10 | 6 | 6 | \(-53/8192\) |
| 11 | 83 | 83 | \(-181/524288\) |

There were no hard templates on fewer than nine types. For the actual adjacency \(E\) after deletions, let \(D=\operatorname{diag}(x)\), \(B=D^{1/2}ED^{1/2}\), and \(T=D^{1/2}\mathbf1_{(0,\infty)}(B)D^{1/2}\). A violating maximizer would have \(0\preceq T\preceq D\), \((ETE)_{ii}=F\), and \((TE)_{ii}>3x_i/4\). The replay checked two integer positive-definiteness certificates per template and a strict scalar contradiction for every retained neighborhood column—**34,693 columns at order 11**. It independently discharged 111,099 other columns by the clique and partition checks. Boundary supports reduce to smaller orders. The margins in the table are stationary contradictions, **not** uniform gaps below \(9/16\).

Indeed, strict clipping permits approach to equality. With lexicographic unordered-pair mask `0x3eb5dfbf9fe3f0` (bit 0 first), take bags
\[
(3k,3k,2k,1,1,1,1,8k-2,8k-2,4k,4k),\qquad k\ge16.
\]
Here \(n=32k\), \(\omega=4\), and every type passes the strict clip. The normalized spectrum approaches that of a balanced four-partite graph, but the labeling \((0,0,0,1,2,1,2,1,2,3,3)\) gives the exact bound \(9n^2/16-s^+\ge24k-10>0\). This is a near-equality family, not a counterexample.
