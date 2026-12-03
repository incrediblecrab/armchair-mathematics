REPORT:

**No counterexample.** The ratio-and-pairing hypothesis certifies every degree \(5\le t\le21\) for **all** \(1\le m\le n\). It also certifies strict positivity of all **10,630,548** full differences with \(256\le n\le512\), \(2\le m\le n\), and \(22\le t\le129\). The evidence favors Conjecture 1.3 but does not prove it.

**Exact ratio certificate.** I computed \(F_k(s)\) from Gessel’s determinant and set \(h_k(s)=F_k(s)-F_{k-1}(s)=P_{s,k}\), checking against independent RSK counts through size 18. Write \(H_s(f)=f(s)f(s+2)-f(s+1)^2\) and \(A_s=H_s(F_k)+H_s(F_{k-1})\). For widths \(k=2,\ldots,20\), respectively, the following indices passed all three integer tests
\[
H_s(h_k)\ge0,\qquad A_{s+1}\ge k^2(k-1)^2A_s,\qquad h_k(s+1)\ge(k-1)^2h_k(s):
\]
`4, 10, 26, 54, 96, 155, 234, 337, 466, 624, 814, 1040, 1304, 1609, 1958, 2355, 2801, 3302, 3858`.

These are infinite certificates: the moment ratios of \(A_s\) are nondecreasing, while the cross moment \(A_s-H_s(h_k)\) grows by at most \(k^2(k-1)^2\) per step. Thus \(r_k(s)=h_k(s+1)/h_k(s)\) stays nondecreasing; its limit is \(k^2\). Direct integer comparisons extended both temporal monotonicity and adjacent-width ordering backwards to \(s=2k\) for \(2\le k\le9\), and to \(s=2k-1\) for \(10\le k\le20\).

**From ratios to full coefficients.** Take the common start \(S\) through width \(t-1\). For \(a=m-1\ge S\) and \(k<l=t-k\), width ordering gives \(X=h_k(a)h_l(n)\ge Y=h_l(a)h_k(n)\). Temporal monotonicity bounds the paired contribution below by \((X-Y)(r_l(a)-r_k(a))\ge0\). The equal-width split is nonnegative directly.

For degree 5, \(S=8\). For every short \(m=2,\ldots,8\), the \(F_4(n+1)-F_4(n)\) domination test certified the entire tail by \(n=23\) or earlier. The finite remainders had **72 positives, two ties, and no negatives**. The least positive was \(10-8=2\) at \((m,n,t)=(3,3,5)\).

Across degrees 5–21, a shorter independent tail check found all **5,343** anchored suffix sums strictly positive: these are the sums over \(j\ge b\) of \(h_{t-j}(m-1)h_j(S+1)-h_{t-j}(m)h_j(S)\). They certify every \(n\ge S\) for short \(m\), since \(r_j(n)\ge r_j(S)\) and the weights \(h_j(n)/h_j(S)\) are nondecreasing in \(j\). Below the anchors, the full differences gave **4,195 positives and 614 ties**. For widths 21–128 the observed ratio start was always \(2k-1\), but it was checked **only through \(n=512\)**; the larger-degree result is not extrapolated.

Together with the supplied research log, a counterexample now requires \(n\ge256\) and \(22\le t\le m+n-65\); if \(n\le512\), it requires **\(t\ge130\)**.
