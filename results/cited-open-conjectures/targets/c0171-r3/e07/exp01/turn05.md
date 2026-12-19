REPORT:

**No counterexample.** The regenerated integer certificate gives \(R-\mathrm{rad}\ge 37/800\) for every graph with \(k=n-2\mathrm{rad}>0\). The hypothesis passes: every legal layer sequence has strictly negative total score. These are bounds, not claims that a graph attains the score maxima.

**Exact maxima of the score bounding \(6000(Q-k)\):**

| Budget | \(r=1\) | \(r=2\) | \(r=3\) | \(r=4\) | All \(r\ge5\) |
|---|---:|---:|---:|---:|---:|
| \(k=1\) | −4968 | −2574 | −2166 | −1758 | −1044 |
| \(k=2\) | −8778 | −5484 | −4452 | −3576 | −1614 |
| \(k\ge3\) | −12000 | −7557 | −3933 | −2079 | −555 |

Two independently implemented score generators and forward and backward budget computations agreed. For \(k\ge3\), the backward verifier checked **5,512,386 ending, 5,679,428 continuation, and 177,447 root inequalities**. These inequalities bound every finite continuation by induction; the last column is not an extrapolation from bounded radii. Its least favorable word, including the root, was \((1,2,3,3,3,2,1)\). Even its relaxed score was \(-555\).

**Graph-to-score audit.** The parent and child reservations follow from centrality: if one neighbor of the center starts geodesics to every vertex of an interior layer \(i\), it reaches earlier layers via the center and later layers via layer \(i\), all within \(r-1\). This rules out singleton interior layers and a single nonroot sender to an interior successor. If a width-two layer at \(2\le i\le r-2\) had an internal edge, a depth-two ancestor of one endpoint would reach both within \(i-1\), and every earlier layer within \(i+1\le r-1\), again contradicting centrality. The independent generator scored literal layer positions, including overlapping root and terminal windows. Direct checks at 12,759 graph centers also found no domination failure.

The large-layer deduction is valid **only in aggregate**. For \(B=\{i:w_i\ge1025\}\ne\varnothing\), put \(x_i=\sqrt{w_i}\), \(y_i=\max_{|j-i|\le2}x_j\), and \(t=\operatorname{mean}_B x_i\). Neighbor degrees are at most \(3y_i^2\). Each maximizing index serves at most five layers, so \(\operatorname{mean}_B y_i\le32+5(t-32)\). Cauchy–Schwarz therefore bounds the mean saving per large layer below by
\[
\left(\frac2{\sqrt3}-\frac1{96}\right)\frac{t^2}{5t-128}
\;\ge\;
\left(\frac2{\sqrt3}-\frac1{96}\right)\frac{512}{25}
\;>\;23.
\]
The stress graph with widths \((1,15876,1025)\) illustrates why this matters: its terminal saving was exactly \(10619/676<23\), but its two large layers together saved at least \(365>46\).

Finally, expanding the edge squares gives \(Q=n-2R\), so the worst certified score implies \(12000(r-R)\le-555\), hence the stated margin. At \(k=0\), the spanning-tree leaf bound gives \(\Delta\le k+2=2\), leaving only even cycles and even paths. Even cycles satisfy \(R=r\), as does \(P_2\); even paths of order at least four have \(R-r=\sqrt2-3/2<0\) and are precisely the excluded violations.
