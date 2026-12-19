REPORT:

**No counterexample found.** The one-arc construction cannot violate \(R\ge\mathrm{rad}\), even with one pendant leaf at each vertex of an arbitrary subset of the rim. Two-hub fans are also ruled out regardless of placement. The tested staggered fans with more hubs had larger positive gaps. This is evidence for the statement, not a proof for all graphs.

**One-arc certificate.** Let \(s\) be the chorded arc’s endpoint distance. Cut an internal edge of the return path. Its endpoints are now at distance \(L+s-1\), and restoring the edge increases \(R\) by at least \(3/2-\sqrt2\), by counting the three affected edge weights. Applying the paper’s Yang–Lu bound to the cut graph gives
\[
R\ge \frac{L+s-1}{2}+\sqrt2-1+\frac32-\sqrt2
=\frac{L+s}{2}\ge\left\lfloor\frac{L+s}{2}\right\rfloor=\mathrm{rad}.
\]

Leaves do not overturn this certificate. For \(L\ge A+4\), label the return path \(0,\ldots,L\). If \(L+s\) is even, centers \(0,1,L\) have disjoint singleton farthest sets; if odd, centers \(1,L\) have disjoint farthest pairs. These sets lie strictly inside the return path: each endpoint is within \(\lfloor(A+s)/2\rfloor\le\mathrm{rad}-2\) of every chorded-arc vertex. Raising the radius therefore requires leaves at three distinct degree-two parents in the even case, or two in the odd case. Each such leaf increases \(R\) by at least \(\gamma=1/\sqrt3+2/\sqrt6-1\). Since \(3\gamma>1\) and \(2\gamma>1/2\), the increase covers the radius rise, using the existing half-unit gap in the odd case. For the sole shorter prescribed case, \(A=2,L=4\), all 64 leaf subsets gave \(R-\mathrm{rad}\ge787693700234701/10^{15}>0\).

**Staggered fans.** When two hubs cover all chords, the degree-count bound certified \(R-\mathrm{rad}>1/10\) for every even rim order and every permitted leaf set. For more hubs, all 819 tested periodic configurations had base gap greater than \(5\), ruling out every leaf extension of those bases since the radius can rise by at most one.

The closest result in the exhaustive two-span searches on \(C_{12}\) came from *short* chords. Number the rim \(0,\ldots,11\) and add \(0\!-\!2\) and \(2\!-\!4\). Every eccentricity is \(5\); the degree-pair counts are \(6,4,2,2\) for \((2,2),(2,3),(2,4),(3,4)\), respectively. Thus
\[
R-\mathrm{rad}=-2+\frac4{\sqrt6}+\frac1{\sqrt2}+\frac1{\sqrt3}
\approx 0.9174502122.
\]
No tested overlap pattern erased that margin.
