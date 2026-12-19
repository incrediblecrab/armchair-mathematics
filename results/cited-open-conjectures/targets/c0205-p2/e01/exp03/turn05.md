REPORT:

**No counterexample exists at \(k=3\) on 9, 10, or 11 vertices.** The best sampled scores were \(7,6,7\), respectively. A separate exact count ruled out score zero at all three orders. This excludes every digraph at those orders, not just the samples: any digraph can be represented by its bipartite arc graph plus the diagonal perfect matching. The computation does not settle larger orders or other \(k\).

Let \(r,s\) count the left and right vertices of degree at least five, \(\ell\) count edges between two degree-four vertices, and \(h\) count edges between two high-degree vertices. A perfect matching avoiding \((4,4)\) edges uses exactly \(p=r+s-m\) high-high edges. For score zero, each of the other \(h-p\) high-high edges \(e=xy\) must be indispensable.

For each such edge, a tight Hall set gives a rectangle \(A_e\times B_e\) containing only \(e\), with \(|A_e|+|B_e|=m-2\). This uses \(|B_e|-1\) nonneighbors at \(x\) and \(|A_e|-1\) at \(y\). None is reused at the same endpoint: for example, two left witness sets at a common head have union of size at most \(m-3\), since the head has degree at least five and only two neighbors in the union. If the sets intersected, the head would be an extra common neighbor outside the neighborhood of their intersection, contradicting Hall expansion on the intersection and union. The right-side argument is symmetric.

Subtracting these required nonneighbors from the available total gives the necessary slack inequality
\[
\sigma=\sum_{v\ {\rm high}}(m-d_G(v))-(m-4)(h-p)
      =m(m-4)+2mp+2\ell-(m-2)h\ \ge 0.
\]
Exact integer enumeration, up to exchanging sides, gave:

| \(m\) | Degree/Hall parameter tuples tested | Tuples surviving \(\sigma\ge0\): \((r,s,p,\ell,h;\sigma)\) |
|---:|---:|---|
| 9 | 1,619 | None |
| 10 | 3,270 | \((5,5,0,3,8;2)\) |
| 11 | 5,849 | \((5,6,0,3,9;2)\) |

**Both surviving tuples require at least four units of slack, but have only two.** Their maximum high-vertex degrees are at most five and six, respectively. An isolated vertex in the high-high graph would therefore leave at least five nonneighbors unused. So there are no isolates, and the degree sum forces at least \(2(r+s-h)=4\) leaves. Every row and column has a high neighbor: this holds for high vertices by nonisolation and for degree-four vertices because \(\ell=3\). Now take a high row leaf \(x\) with sole high neighbor \(y\). If its witness used every nonneighbor of \(x\), then \(B_{xy}\) would contain **every high column**. But \(|A_{xy}|\ge d_G(x)-3\ge2\), and the other row in \(A_{xy}\) has a high neighbor, giving a second edge in the rectangle. Thus each leaf leaves at least one nonneighbor unused, including column leaves by symmetry. This rules out both tuples.

The closest sampled digraph illustrates why connectivity alone was insufficient. Its zero-based out-neighbor masks were `(532,680,25,550,7,385,404,97,240,330)`, with bit \(j\) denoting head \(j\). It had five degree pairs \((3,4)\) and five \((4,3)\), and passed all 56 deletions of at most two vertices. But **six of its 35 arcs were noncritical**: deleting any one of \(1\to5,\ 3\to2,\ 6\to4,\ 6\to7,\ 8\to5,\ 8\to7\) still passed all 56 checks.
