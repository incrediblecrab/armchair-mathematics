REPORT:

**No counterexample exists in this family.** For integers \(k\ge2\) and \(s\ge1\), the minimum of \(R-\mathrm{rad}\) is \((5+\sqrt3)/2>0\), attained at \(k=2,s=1\).

For the radius certificate, a two-edge hub-to-hub step moves at most two cyclic positions, and moves of both one and two are available. Thus hubs at cyclic separation \(j\) have distance \(2\lceil j/2\rceil\). A hub is exactly \(2k+1\) edges from every page centered opposite it: the nearest incident hub is \(2k-1\) positions away. This supplies a distance witness for every hub and every page. The leaf is \(2k+2\) edges from a page opposite hub \(0\), while hub \(0\) reaches every hub within \(2k\) and every page within \(2k+1\). Hence \(\mathrm{rad}=2k+1\).

Counting edges at the ordinary hubs, the two hubs neighboring \(0\), hub \(0\) excluding its leaf, and the leaf edge gives respective counts \(3(L-3),\,2(s+2),\,s+2,\,1\) with degree products \(9,\,3(s+2),\,3(s+3),\,s+3\). Therefore
\[
R-\mathrm{rad}
=\frac L2-4+2\sqrt{\frac{s+2}{3}}
+\frac{s+2+\sqrt3}{\sqrt{3(s+3)}}.
\]
The first term is nonnegative since \(L\ge8\). Both radical terms increase with \(s\) (the last derivative has the sign of \(s+4-\sqrt3\)), giving the stated minimum.

An explicit above-threshold test is \(k=16,s=64\): here \(c-2\Delta=57>4\sqrt{3\cdot67}\), yet the exact gap is \(28+2\sqrt{22}+(66+\sqrt3)/\sqrt{201}>0\). More generally, if \(L/\sqrt{s}\to b\), then \((R-\mathrm{rad})/\sqrt{s}\to b/2+\sqrt3\). The gap grows rather than closes; this rules out the proposed construction, not counterexamples in other families.
