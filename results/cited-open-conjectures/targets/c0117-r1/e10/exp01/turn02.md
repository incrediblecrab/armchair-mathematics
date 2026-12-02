REPORT:

**No counterexample.** The proposed lower bound certifies \(D(m,n,d)>0\) for every \(n\ge m\) in all 12 requested \((d,m)\) pairs, once combined with exact convolution below the anchors. Together with the supplied exclusions, this rules out every degree \(d\le10\) as a source of counterexamples. It does not prove Conjecture 1.3.

Writing \(r=d-1\) and \(q=(r-1)^2\), these are the first anchors \(N\ge m\) satisfying both \(L(N)>0\) and \(u_r(N+1)\ge q\,u_r(N)\). Entries correspond to increasing \(m\).

| \(d\) | \(m\) | First \(n\) meeting the growth condition | First joint anchors \(N\) |
|---|---|---:|---|
| 8 | 13–14 | 72 | 80, 85 |
| 9 | 13–16 | 110 | 110, 110, 110, 115 |
| 10 | 13–18 | 160 | 160, 160, 160, 160, 160, 160 |

Every anchor is at most 160, so there was **no gap starting at 257**. Direct integer convolution for \(m\le n\le257\) gave **2,918 positive coefficients**, with none zero or negative. I computed \(u_j(s)\) from Gessel’s determinant and used \(P_{s,j}=u_j(s)-u_{j-1}(s)\). Writing \(L=A-B\) with \(A=(r-1)u_r\), the exact integer comparisons at every tabulated anchor gave \(1000A(N)\ge1094B(N)\) and \(1000u_r(N+1)\ge1001q\,u_r(N)\).

The anchors propagate: inserting the maximum in any of the first \(r\) slots preserves an LIS of length \(r\), giving \(P_{n+1,r}\ge rP_{n,r}\). Keeping only the \(k=1\) positive product term and using \(P_{n,j}\le u_j(n)\) on the remaining subtractions gives \(D\ge L\). Since \(u_j(n)\) is the \(n\)-th moment of \(|\operatorname{tr}U(j)|^2\), its growth ratios are nondecreasing and at most \(j^2\). Thus after the anchor \(A\) grows by at least \(q\) per step and \(B\) by at most \(q\).

**Uniform cutoff.** In fact \(D(m,n,d)>0\) whenever \(r=d-1\ge2\), \(n\ge m\ge2\), and
\[
n\ge \left\lceil r^3\ln r+r\ln(m!)\right\rceil .
\]
Schur–Weyl duality and Cauchy–Schwarz give \(u_r(n)\ge r^{2n}/\binom{n+r^2-1}{r^2-1}\): the squared tableau dimensions sum to \(u_r(n)\), and the squared Schur-module dimensions sum to the binomial coefficient by the Cauchy identity. To bound that denominator, put \(t=(r-1)/r\). The single term \(\binom{n+r^2-1}{r^2-1}t^n\) is strictly less than the full negative-binomial series \((1-t)^{-r^2}=r^{r^2}\). Consequently,
\[
\frac{u_r(n)}{q^n}>\frac{(r/(r-1))^n}{r^{r^2}}>m!
\]
at the stated cutoff, since \(\ln(r/(r-1))>1/r\). Meanwhile \(B(n)\le(m!+r-2)q^n\le(r-1)m!q^n<A(n)\).

Hence throughout \(d<3m-4\), **\(\lceil27m^3\ln(3m)+3m^2\ln m\rceil\)** is an explicit cutoff independent of \(d\). The hypothesis succeeds as an exclusion method; any counterexample in the remaining range must lie below that cutoff.
