REPORT:

**No counterexample in the two-site cloning family tested.** The search covered all 2,274 unlabeled trees of orders 7–13, with 10,088 eligible edge–endpoint markings and 1,220,648 two-site multiplicity choices. Increasing either multiplicity by one anywhere on the grid \(1\le p,q\le12\) **increased** \(R-\mathrm{rad}\) by at least \(1174929601777/10^{13}\), certified by integer square-root bounds on the edge weights.

| Cloning | Exact minimum of \(R-\mathrm{rad}\) |
|---|---:|
| Neither site | \(\sqrt6+2\sqrt2-\tfrac72\) |
| One site | \(\tfrac{\sqrt6}{3}+\tfrac{2\sqrt3}{3}+\sqrt2-\tfrac76\) |
| Both sites | \(\tfrac{\sqrt6}{6}+\tfrac{\sqrt2}{2}+\tfrac{5\sqrt3}{3}-\tfrac43\) |

**Certificate for the two-site minimum.** Take \(U\) with edges \(01,12,13,04,06,45\). Subdivide every edge once, attach a new leaf at vertex \(5\), and replace each of \(0,1\) by two independent twins. The extended tree has diameter \(9\) and radius \(5\). Cloning preserves distances between distinct sites, and copies of the same site are only two steps apart, so the radius remains \(5\).

The degree pairs \((1,2),(1,3),(2,2),(2,3),(3,3),(3,4)\) have edge counts \(1,3,2,1,8,4\), respectively. Thus \(R=\tfrac{11}{3}+\tfrac{\sqrt6}{6}+\tfrac{\sqrt2}{2}+\tfrac{5\sqrt3}{3}\). Even at this minimum the gap is strictly positive, and the second cloned site never improved on its one-site control. This rules out the proposed search range, not a counterexample in general.
