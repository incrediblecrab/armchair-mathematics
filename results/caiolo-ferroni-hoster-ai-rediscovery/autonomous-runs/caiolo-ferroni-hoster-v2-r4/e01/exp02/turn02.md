REPORT:

**The entire \(K_{3,4}\) gain-arrangement family is excluded.** For every integer \(m\ge2\), its dual Chow polynomial has six distinct negative real zeros. This rules out the proposed counterexample family, not a counterexample elsewhere.

Write \(H_m^*(x)=x^3R_m(2+x+x^{-1})\), with \(R_m(y)=ay^3+by^2+cy+d\). The exact coefficient polynomials are:

| | \(m^6\) | \(m^5\) | \(m^4\) | \(m^3\) | \(m^2\) | \(m\) | \(1\) |
|---|---:|---:|---:|---:|---:|---:|---:|
| \(a\) | 115 | 150 | -48 | -138 | -66 | -12 | -1 |
| \(b\) | 2937 | 4464 | 1617 | -1112 | -1512 | -612 | -92 |
| \(c\) | 6793 | 12450 | 11535 | 3352 | -552 | -588 | -211 |
| \(d\) | 1096 | 2502 | 3519 | 1842 | 1128 | 312 | 130 |

**Uniform root certificate.** Put \(t=m-2\). The minimum coefficients, in powers of \(t\), of \(R_{2+t}(-4)\) and \(-R_{2+t}(-1)\) are respectively \(13556\) and \(2875\). Both polynomials are therefore strictly positive for \(t\ge0\). The table likewise gives \(a,d>0\) there. Thus \(R_m\) has one root in each of
\[
(-\infty,-4),\qquad(-4,-1),\qquad(-1,0).
\]
Each such root \(y\) gives two distinct negative reciprocal roots of \(x^2+(2-y)x+1=0\). The discriminant check agrees: \(\operatorname{disc}_y(R_m)\) has degree 24 in \(m\), value \(59023728904634840008872\) at \(m=2\), and no real zero on \([2,\infty)\).

**Computation from the definitions.** With \(U=\zeta^{\rm sgn}\) and \(W=(\zeta^{\rm rev})^{\rm sgn}\), the dual kernel is \(W^{-1}U\), so Definition 2.4 gives \((U-xW)H^*=(1-x)W\). For the top column \(h_s=H^*_{s,\hat1}\), this yields \(h_{\hat1}=1\) and
\[
h_s=(-x)^{r_s}-\sum_{T>s}N_{sT}(-1)^j(1+x+\cdots+x^j)h_T,\qquad j=r_s-r_T,
\]
where \(r_s\) counts free blocks and the sum runs over all strict support coarsenings. I used \(N_{sT}=m^{\sum_C(k_C-1)}\) on 1,351 supports grouped into 58 symmetry types. Along a chain to the top, at least one of the seven free blocks is absorbed rather than merged, so the total gain exponent is at most six. Hence the exact evaluations at \(m=2,\ldots,8\) determine the table for the whole family; \(m=9\) independently matched the interpolation.
