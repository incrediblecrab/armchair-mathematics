REPORT: No counterexample. The high-degree insertion hypothesis holds with a cutoff smaller than \(m^3\). The exact computations also settle **every degree at \(m=11\)** and **degree \(d=11\) for every \(m\le n\)**. This favors Conjecture 1.3 but does not prove it.

**High degrees.** Write \(s=m-1\). The proposed shape bound sharpens to
\[
p(s,i-1)\le (s-1)^2p(s,i),\qquad 2\le i\le s.
\]
To see this, delete the bottom-right cell of each width-\((i-1)\) shape \(\lambda\), grouping by the resulting \(\mu\). Because \(i\le s\), the deletion is below the first row. The first-row extension \(\rho\) of \(\mu\) is therefore absent from its group. Young branching gives
\[
\sum_{\lambda\text{ in group}} f^\lambda
\le s f^\mu-f^\rho\le(s-1)f^\rho.
\]
Squaring bounds the sum of squares. Distinct \(\mu\) give distinct width-\(i\) shapes \(\rho\), so Robinson–Schensted gives the claim. Exact branching checked all 496 inequalities through \(s=32\); equality occurred precisely at \(i=s\), where the bound is sharp.

Set \(a=p(s,i), b=p(s,i-1), c=p(m,i)\). Inserting the maximum gives \(c\le sa+mb\): at least one short-side slot increases the LIS. For a long-side permutation of LIS length \(\ell=d-i\), let \(u\) be the number of increasing slots. Its signed contribution is
\[
F=(n+1-u)a+ub-c.
\]
For \(i=m\), this is exactly \(u-1\ge0\). For \(1\le i\le s\) and \(d\ge2m-2\), there are at least \(\ell\ge s\) preserving slots. Thus \(u\ge m\) gives \(F\ge0\). If \(u<m\) and \(b\le a\), then \(F\ge(n-2s)a\). If \(u<m\) and \(b>a\), the minimum is at \(u=1\), giving \(F\ge(n-s)a-sb\). The shape bound now shows that **every contribution is nonnegative** once
\[
n\ge N_{\rm ins}(m)=\max\{m,\ s[1+(s-1)^2]\},\qquad m\ge2.
\]

**All-degree cutoff.** For \(m\ge3\), put \(K=2m-4\). Below the high-degree range, \(k=d-1\le K\). The supplied raw Haar threshold increases with \(k\), so an explicit sufficient integer cutoff, uniform in \(d\), is
\[
\max\!\left\{N_{\rm ins}(m),\
\left\lceil\frac{8K}{15}\log\!\left((2K)^{4K^2}[1+(K-1)^2+m!]\right)\right\rceil\right\}.
\]
Degrees \(d\le2\) need no moment estimate. This cutoff is \(O(m^3\log(2m))\). At \(m=11\) its two entries are **820** and **44,753**; using the exact power comparison instead of the logarithmic relaxation lowers the latter to **43,427**.

**Exact \(m=11\) result.** For every \(d\ge11\), both insertion endpoints \(u=1,n-\ell+1\) pass from \(n=19\) onward. For \(d=3,\ldots,10\), the respective sufficient cutoffs after combining endpoints and moment ratios were \(11,19,28,38,49,55,23,18\). Direct convolution of the exact LIS counts in the residual ranges gave **269 positive coefficients and 8 zeros**, with smallest positive value \(2\) at \((m,n,d)=(11,11,21)\). The distinction between an endpoint and a counterexample matters: at \((11,18,12)\), the permutation \((17,16,\ldots,1,18)\) contributes \(-1\), but the **full coefficient is \(31\,036\,787\,655\,000\,497\,256\,010>0\)**.

**Exact \(d=11\) result.** Using Gessel’s determinant for the cumulative counts \(V_s=c(s,10)\), \(W_s=c(s,9)\), the first center passing both moment propagation tests was \(467\): \(H_{467}\ge B_{467}\) and
\[
\left\lfloor10^9 H_{468}/(8100H_{467})\right\rfloor=1\,000\,361\,866.
\]
Direct checks back from that center found the last negative width-10 log-convexity difference at \(19\). All smaller widths have certified centers at most \(19\), so symmetric convexity covers \(m\ge20\).

For \(2\le m\le19\), put \(G_n=V_{n+1}-V_n\) and \(R_n=(81+p(19,2))W_n+19!\,c(n,8)\). Keeping the width-9 term separate gives \(D\ge G_n-R_n\). At \(n=222\),
\[
\left\lfloor10^6G_n/R_n\right\rfloor=8\,583\,350\,483,\qquad
\left\lfloor10^6V_{n+1}/(81V_n)\right\rfloor=1\,000\,098.
\]
Thus \(G_n\) grows thereafter by a factor of at least \(81\), by moment log-convexity, while \(R_n\) grows by at most \(81\). Exact convolution for \(m\le n<222\) gave **3,787 positives and 20 zeros**, with smallest positive value \(2\) at \((6,6,11)\). Together with the supplied exclusions, any counterexample now requires **both \(m\ge12\) and \(d\ge12\)**.
