REPORT:
No counterexample emerged. The Tracy–Widom curvature hypothesis looks unpromising through depth 32: all **11,649** tested curvatures were certified strictly positive, not merely positive to floating-point precision.

I tested \(C_0=-(\log F_2')''\) and \(C_{j+1}=2C_j-(\log C_j)''\) at all 353 sites \(s=-20+i/8\), \(0\le i\le352\), for \(0\le j\le32\). The sign certificates used order-136 Painlevé II Taylor expansions with outward-rounded dyadic arithmetic. Writing \(B_j=C_j/2^j\), the depth-32 grid minimum, observed at the right endpoint \(s=24\), satisfied
\[
\frac{201618034717911}{10^{15}}
\le \min_s B_{32}(s)\le
\frac{201618034717912}{10^{15}}.
\]
The largest *relative* loss occurred near \(s=3/8\): the grid minimum of \(B_{32}/B_0\) lay between \(929460901810864/10^{15}\) and \(929460901810865/10^{15}\). Thus even there the normalized curvature retained more than 92.9% of its initial value.

Finite-mesh tests agreed. For both sampled densities \(F_2'(s)\) and cell masses \(F_2(s)-F_2(s-h)\), with \(h=1/4,1/8,1/16,1/32\), every tested \(L\)-iterate through depth 32 was positive wherever its full stencil fit. The maximum neighbor ratio \(a_{k-1}a_{k+1}/a_k^2\) fell below \(1/5\) by depths \(7,9,11,13\), respectively.

These are certificates for the sampled Tracy–Widom quantities, **not** for permutation counts. No negative site nominated an \((n,k)\) for exact Gessel differencing. The experiment therefore gives no counterexample to Conjecture 1.2 and does not prove it.
