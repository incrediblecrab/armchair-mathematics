REPORT:

**No counterexample in the proposed range.** Across all 17,815 nonisomorphic connected irregular bases on 7–9 vertices with cycle rank 3–5, every one of the 401,177 nonempty chord signings gave a cover with \(R>\mathrm{rad}\). Changing the signing changed the radius on 15,741 bases, but never enough to close the gap.

| Base cycle rank \(\beta\) | Bases | Signings | Exact minimum \(R-\mathrm{rad}\), attained at each base order 7, 8, 9 |
|---:|---:|---:|---|
| 3 | 2,668 | 18,676 | \(2(\sqrt6-1)/3\) |
| 4 | 5,441 | 81,615 | \(2\sqrt2+4\sqrt3/3-10/3\) |
| 5 | 9,706 | 300,886 | \(\sqrt2+2\sqrt3-3\) |

**Closest cover.** Start with the cycle \(0,1,2,3,4,5,0\) and add vertex \(6\) adjacent to \(0,1,5\). Make \(45\) the only edge that crosses sheets. BFS gives eccentricity \(6\) at all 14 lifted vertices, so \(\mathrm{rad}=6\). The lift has 4 edges of degree product 4, 4 of product 6, and 10 of product 9. Thus
\[
R-\mathrm{rad}=\frac4{\sqrt4}+\frac4{\sqrt6}+\frac{10}{\sqrt9}-6
=\frac{2(\sqrt6-1)}3>0.
\]

The search fixed a positive spanning tree in each base, exhausted all \(2^\beta-1\) connected signing classes relative to that tree, and computed radii by BFS from one copy of every base vertex. The degree-sum comparisons used integer square-root bounds, not floating-point tolerances. This rules out the hypothesis in the tested range; it does not prove the statement for larger covers or general graphs.
