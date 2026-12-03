REPORT:
**The one-hub cycle family contains no counterexample.** Its exact minimum of \(R-\mathrm{rad}\) is \((\sqrt6-1)/3>0\). I checked all 5,003 cyclic gap profiles up to rotation and reflection for cycle lengths \(3\le N\le16\), using edge-degree products for \(R\) and shortest-path distances for the radius. The following calculation covers all \(N\).

Let \(d\ge3\) be the number of spokes, \(g\) the largest gap, and \(a\) the number of unit gaps. The rim has \(N-2d+a\) edges of degree type \(2\!-\!2\), \(2(d-a)\) of type \(2\!-\!3\), and \(a\) of type \(3\!-\!3\). Including the spokes gives
\[
R=\frac N2-\left(1-\frac2{\sqrt6}\right)d+Ba+\sqrt{d/3},
\qquad B=\frac56-\frac2{\sqrt6}.
\]
The hub has eccentricity \(r=1+\lfloor g/2\rfloor\), and no vertex does better. The largest gap and its two spokes form an isometric \((g+2)\)-cycle: the rest of the rim takes at least two edges between the gap endpoints, no shorter than going via the hub. Each vertex on that cycle therefore has eccentricity at least \(r\); each vertex outside it is at least \(r\) from a middle vertex of the gap.

At fixed \(d\), extending an odd largest gap by one raises the radius by one but raises \(R\) by at most \(1/2\). With an even largest gap held fixed, shortening any other nonunit gap to one leaves the radius unchanged and lowers \(R\) by at least \(1/2-B>0\). Thus the minimum occurs with one even gap and all others unit. Substitution gives
\[
\min(R-\mathrm{rad})=\frac d3+\sqrt{d/3}-\frac32-B,
\]
which increases with \(d\). The overall minimum is attained on \(C_4=(0,1,2,3,0)\) with a hub joined to \(0,1,2\): five edges have degree product \(9\), two have product \(6\), and \(\mathrm{rad}=2\). Hence \(R-\mathrm{rad}=5/3+2/\sqrt6-2=(\sqrt6-1)/3\).

With no unit gaps, \(R\) does fall below the bare-cycle value \(N/2\) starting at \(d=10\). It never falls below the **new** radius. This rules out the proposed construction, not counterexamples in other graph families.
