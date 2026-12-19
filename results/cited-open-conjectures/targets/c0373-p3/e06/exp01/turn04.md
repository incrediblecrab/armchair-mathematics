REPORT:

The continuum hypothesis holds on the tested window: **\(w_h(s)\ge 325753/10^6\) for every \(s\in[-8,8]\) and every integer \(h\ge0\).** No negative curvature was found to target an exact finite LIS row. This supports Conjecture 1.2 but does not prove it or produce a counterexample.

For the finite-depth certificate, I enclosed the Hastings–McLeod data at \(s=64\) using Airy expansions with first-omitted-term bounds, then propagated \(q,q'\) by validated Taylor steps. At each center \(c=i/8\), \(-64\le i\le64\), I used \(u=(q')^2-sq^2-q^4\), \(y=q'/q\), and \(g=q^2/u\) to initialize \(w_0=q^2+2yg+g^2\). All **129 disks** passed through depth 24. On the disks \(|s-c|\le(48-h)/96\), the weakest certified real-part lower bound through depth 24 was \(325753/10^6\), at depth 4. At depth 24 the lower bound was \(329355/10^6\).

For the infinite tail, each depth-24 disk had its own bounds \(\Re w_{24}\ge m>0\) and \(|w_{24}|\le M\). Shrinking the disks by \(\delta_j=(4/5)^j/30\) leaves radius \(1/12\), enough to cover the intervals between centers. With \(Q=(M+m/2)/(m/2)\), the total Cauchy bound for all subsequent changes was
\[
\sum_{j\ge0}\frac{2^{-25-j}(2Q+Q^2)}{\delta_j^2}
=\frac{900(2Q+Q^2)}{2^{25}}\frac{32}{7}
\;\le\;\frac{11498}{10^6}\,\frac m2
\]
on every disk. The largest budget fraction occurred at \(c=8\). Since it is less than one, the \(m/2\) error bound closes by induction; in fact every later real curvature exceeds \(327461/10^6\). The all-depth conclusion is for the limiting density on this window, not for the integer counts \(P_{n,k}\).
