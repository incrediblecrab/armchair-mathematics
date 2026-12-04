REPORT:
**No tree is a counterexample.** The pruning hypothesis holds at every order: every nonpath tree satisfies \(R-\mathrm{rad}\ge \sqrt3-\tfrac32>0\). This leaves graphs containing cycles unresolved.

Fix a diameter path of length \(D\) and grow the tree from it one leaf at a time. Every intermediate subtree still has diameter \(D\), so its radius stays \(\lceil D/2\rceil\). If a leaf is attached to a vertex of old degree \(d\), put \(S=\sum_{u\sim v}1/\sqrt{d_u}\le d\), using the old degrees. The exact change in the edge sum is
\[
\Delta R=\sqrt{d+1}-\sqrt d
 +(d-S)\left(\frac1{\sqrt d}-\frac1{\sqrt{d+1}}\right)>0.
\]
The first attachment must be internal, so \(d=2\). For \(D\ge2\), the starting path has \(R=(D-2)/2+\sqrt2\), hence gap at least \(\sqrt2-\tfrac32\). Adding the first increment of at least \(\sqrt3-\sqrt2\) proves the bound.

Exact computation checked all 120 internal attachment sites for \(2\le D\le16\). For every \(D\ge3\), the smallest increment occurs one step from an endpoint: this maximizes \(S\), whose coefficient in \(\Delta R\) is negative. The sharp gap for odd \(D\ge3\) is attained already by the path \(0-1-2-3\) with leaf \(4\) attached to \(1\):
\[
R-\mathrm{rad}=\frac2{\sqrt3}+\frac1{\sqrt6}+\frac1{\sqrt2}-2.
\]
The fixed-diameter minimum is exactly \(\tfrac12\) larger for even \(D\ge4\); for \(D=2\) it is \(\sqrt3-1\).

For paths themselves, the gap is \(\sqrt2-1>0\) at odd order, \(\sqrt2-\tfrac32<0\) at even order at least four, and zero for \(P_2\).
