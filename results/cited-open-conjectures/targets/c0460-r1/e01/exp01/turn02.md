REPORT:

**No counterexample: the minimum of \(R-\mathrm{rad}+1\) over the entire separated-spoke family is \(\sqrt6\).** It occurs at \(q=1,h=3\) for every even \(g\ge2\). Exact degree counts and breadth-first distances agreed with the formulas below on all 120 tested parameter triples.

Each block contributes \(g-2\) edges of degree pair \((2,2)\), \(2h\) of pair \((2,3)\), and \(h\) spokes of pair \((3,h)\). Thus
\[
R=q\left[\frac{g-2}{2}+h\sqrt{\frac23}+\sqrt{\frac h3}\right].
\]
Replacing each marked interval by the two-edge route through its hub gives a cycle of length \(K=q(g+2)\). Mapping each omitted vertex to its hub does not increase distances, so every vertex is at least \(K/2\) from the cycle vertex antipodal to its image. Conversely, take a gap midpoint and choose its antipode as center. The midpoint is at least two steps from every hub, so the center is at most \(K/2-2\) from every hub. Every omitted vertex is within two steps of its hub. Hence \(\mathrm{rad}=K/2\) exactly, and
\[
R-\mathrm{rad}+1
=1+q\left[h\sqrt{\frac23}+\sqrt{\frac h3}-2\right]
\ge 1+q(\sqrt6-1).
\]
Increasing \(g\) leaves the margin unchanged; increasing \(q\) or \(h\) makes it larger.

**The induced-path bound does fail.** On the cycle labeled \(0,\ldots,2159\), add 108 hubs, joining hub \(i\) to \(20i+2j\) for \(0\le i<108,\ 0\le j<10\). The graph has 2,160 edges of pair \((2,3)\) and 1,080 of pair \((3,10)\), giving \(R=360\sqrt6+36\sqrt{30}<1079\). The backbone vertices \(0,\ldots,2158\) induce a path of length \(2158\), whose half-length is \(1079\). But the graph’s radius is only \(216\). The hub shortcuts therefore defeat the path estimate, not the paper’s radius inequality; the general conjecture remains unresolved.
