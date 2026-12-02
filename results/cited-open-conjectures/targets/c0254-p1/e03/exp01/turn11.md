REPORT:

**No counterexample was found.** The invariant \(P=(1\in S)\lor(-1\in F)\) survived every test. In fact, a first failing bridgeless core would need a cubic piece with **at least 12 vertices** after suppressing degree-two paths and splitting along two-edge cuts. This rules out arbitrarily many A/B attachments on the smaller pieces, not just the finite layouts enumerated.

The direct census covered all **523** unrooted cores of orders 3–10, taking every degree-two root and every A/B assignment on each representative. The **45,855** layouts gave 135 distinct exact \((S,F)\) signatures:

| \(1\in S\) only | \(-1\in F\) only | Both | Neither |
|---:|---:|---:|---:|
| 536 | 12 | 45,307 | 0 |

The computation required the monochromatic edges to form a matching. Direct enumeration of the expanded gadgets gave exactly two legal black-root colorings of A, both with \(D=1\) and neither free; B had exactly four, all with \(D=-1\) and all free. For each legal core coloring, I included every subset of free B sites at which the attachment edge could be monochromatic. The target \(S=\{-1\},F=\varnothing\) never occurred.

**Why the bound extends to unbounded cores.** Exact endpoint tables showed that each of `AA`, `AB`, `BA`, `BB` can replace a bare edge with zero net imbalance and no increase in monochromatic degree at either endpoint. Thus every path reduces, for purposes of lifting a witness, to a bare edge, one A, or one B. Cycles of every length passed separately. For two-edge cuts, a fourth representative was needed: two cubic vertices joined by two paths, each containing one A site, with one external edge at each cubic vertex. I checked the triple-edge base and every distinguished-edge orbit of every simple 3-edge-connected cubic kernel through order 10. Every opened, decorated piece simulated at least one of the four representatives; every root-closed piece satisfied \(P\). Consequently one can replace a side of a two-edge cut, find a witness on the smaller core, and lift it without changing \(D\) or losing root freedom. At order 10 alone, **all \(64\cdot4^{16}=274,877,906,944\) layouts attained \(1\in S\)** without needing the free-root alternative.

For three tested lobes at a black center, choose white roots and let \(m\) use the \(-1\in F\) witness. Then \(D=-2+2m\), which works for \(m=0,1,2\). If \(m=3\), reversing one free lobe changes \(D=4\) to \(D=2\) legally. Thus none of these signatures can yield a counterexample at a center. **Adding more attachments to the covered pieces is a dead end; the evidence favors Conjecture 1.2 but does not settle it.**
