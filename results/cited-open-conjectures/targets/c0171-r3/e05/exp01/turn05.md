REPORT:

**No non-excluded counterexample exists under the stated definitions.** The regenerated four-band certificate passed every ending, transition, and root check. It gives the computer-assisted bound \(R-\mathrm{rad}\ge 37/800\) whenever \(k=n-2\mathrm{rad}>0\), slightly stronger than the reported \(89/2000\).

Since \(Q=n-2R\), an upper bound on \(Q-k\) gives a lower bound on \(R-\mathrm{rad}=(k-Q)/2\). The exact results were:

| \(k\) | Maximum certified \(6000(Q-k)\) bound for \(r=1,2,3,4,\ge5\), respectively | Ending / transition / root inequalities checked | Certified \(R-r\) |
|---|---|---|---|
| \(1\) | \(-4968,-2574,-2166,-1758,-1044\) | 32 / 48 / 15 | \(\ge 87/1000\) |
| \(2\) | \(-8778,-5484,-4452,-3576,-1614\) | 243 / 486 / 35 | \(\ge 269/2000\) |
| \(\ge3\) | \(-12000,-7557,-3933,-2079,-555\) | 5,512,386 / 5,679,428 / 177,447 | \(\ge 37/800\) |

**Why this covers every radius.** Turn 3 exported the score and potential tables to `k1.npz`, `k2.npz`, and `k3.npz`, reopened them, and checked each legal ending \(E\le U(s)\) and each legal transition \(W(s,t)+U(t)\le U(s)\). Induction on the number of remaining layers therefore bounds every finite continuation; the proof does not depend on assuming that an observed stabilization persists. Turn 4 independently regenerated the scores from literal layer positions, using squared integer comparisons instead of the square-root rounding formula. All score fingerprints matched, including the direct short-radius tables and the overlapping first and last windows. The maxima above are bounds on relaxed scores, not claims of graph attainment.

Two points matter in applying the tables to graphs. First, no neighbor of a center can begin geodesics to every vertex of an interior layer: it would then have eccentricity at most \(r-1\). Consequently no nonroot vertex can parent an entire interior successor layer. The scorer reserves one parent for every nonroot vertex, including leaves, and one child for each of two distinct senders to an interior successor, or one sender to a terminal successor. The width-two prohibition on a same-layer edge is used only at positions \(2\le i\le r-2\): a depth-two ancestor of one endpoint would otherwise be within \(i-1\) of both and within \(r-1\) of the whole graph.

Second, the unbounded-band saving is **aggregate**. For \(B=\{i:w_i\ge1025\}\), put \(x_i=\sqrt{w_i}\) and \(y_i=\max_{|j-i|\le2}\sqrt{w_j}\). A maximizing index belongs to \(B\) and serves at most five indices, so \(\sum_B(y_i-32)\le5\sum_B(x_i-32)\). With \(t\) the mean of \(x_i\) on nonempty \(B\), Cauchy–Schwarz gives
\[
\frac1{|B|}\sum_B\frac{x_i^2}{y_i}\ge\frac{t^2}{5t-128}\ge\frac{512}{25},
\]
where the last inequality is \((5t-256)^2\ge0\). Neighbor degrees are at most \(3y_i^2\), so the total saving exceeds \((2/\sqrt3-1/96)(512/25)|B|>23|B|\). No individual wide layer is assumed to save 23.

Finally, \(k=0\) forces \(\Delta\le k+2=2\) by the spanning-tree leaf bound, leaving only even-order paths and cycles. Even cycles and \(P_2\) have equality. Every even path of order at least four has \(R-r=\sqrt2-\tfrac32<0\). **Those excluded paths are exactly the violations.**
