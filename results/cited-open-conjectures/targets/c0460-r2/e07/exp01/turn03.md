REPORT:

No counterexample was found. **At rank \(k=257\), no reduced edge-minimal counterexample can have \(\Delta\ge161\).** This closes the first open profile range in the research log without enumerating corridor lengths. It supports \(R\ge\mathrm{rad}-1\), but does not prove it in general or independently verify the earlier small-degree screen.

For a degree-two cycle vertex, deleting the edge to its lower-degree neighbor preserves connectivity. Over every possible neighbor degree \(2\le p\le515\), the largest certified upper bound on the two positive terms in the normalized deletion formula occurred at \(p=3\) and was
\[
\frac{119599460149637367}{125000000000000000}<1.
\]
Thus deletion strictly lowers \(R\) and cannot lower the radius. In an edge-minimal violation, **every corridor with an unmarked degree-two interior is therefore a bridge**.

This gives a short rank-257 certificate. Suppressing those corridors leaves a simple endpoint graph with \(h\ge\Delta\). A spanning tree containing a maximum core star gives \(H\ge t+\Delta-3\), where \(t\) is the number of tails. Each of the at least \(k+2=259\) cyclic edges is direct and subtracts more than \(1/30\) from the endpoint upper bound on \(S\). For each endpoint of core degree \(c\) and tail mark \(b\), exact squaring verified
\[
1+\frac c2-\frac{\sqrt2\,c+2b}{\sqrt{c+b}}
\le \frac1{18}+\sigma(c-3).
\]
Using \(\sum(c-3)=512-h\) gives the following bounds. A violation requires \(S-H=2(\mathrm{rad}-1-R)>0\).

| \(\Delta\) | \(\sigma\) | Certified upper bound on \(S-H\) |
|---|---:|---:|
| \(161\)–\(191\) | \(5/12\) | \(-2059/180\) |
| \(192\)–\(515\) | \(1/2\) | \(-809/30\) |

**The individual deletion tests were strictly stronger than their component sums.** To test this at \(\Delta=161\), I joined four hubs in a path and attached respectively \(80,79,79,19\) petals. Each petal was a triangle or square sharing only its hub, with one leaf on every nonhub petal vertex. Including all bridge and tail contributions, every one of the \(10{,}368{,}000\) triangle-count profiles passed every component sum. Only **one** passed every individual cyclic edge: all petals square. In every triangle, deleting the edge opposite the hub lowered \(R\).

All 27 reduced bridge-length triples for that survivor were checked. If \(L\) is total bridge-path length, \(s\) the coordinate of a vertex’s attachment on that path, and \(j\) its distance from the attachment, its computed eccentricity was \(3+j+\max(s,L-s)\). The radii \(5,6,7,8\) occurred \(4,13,9,1\) times. The exact index in each case was
\[
R=\frac{771}{\sqrt3}+\frac{514}{3}
+\frac{160}{\sqrt{483}}+\frac{316}{\sqrt{480}}+\frac{38}{\sqrt{117}}
+\sum_{\text{three bridges}} B(p,q,\ell),
\]
where the successive hub degrees are \(161,160,160,39\), \(B(p,q,1)=1/\sqrt{pq}\), and \(B(p,q,\ell)=1/\sqrt{2p}+1/\sqrt{2q}+(\ell-2)/2\) for \(\ell=2,3\). The \(514/3\) term alone exceeds every \(\mathrm{rad}-1\). Thus the pointwise condition is useful for pruning, but passing it is not evidence of a violation.
