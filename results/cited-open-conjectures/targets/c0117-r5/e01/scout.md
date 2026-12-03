I know of **no explicit counterexample** from the pre-paper literature. The strongest conclusion I can draw from the classical formulas is that **every upper-edge ray in hypothesis 3 is eventually strictly positive**. That narrows the search but does not settle the conjecture.

1. **Diagonal near the peak.** The Robinson–Schensted correspondence and the Frame–Robinson–Thrall hook-length formula give two ways to obtain the tableau counts: compute \(f^\lambda\) by corner removal, or independently as \(s!/\prod_{c\in\lambda}h(c)\). Thus a candidate \((r,r,d)\) found by the recurrence can be certified by recomputing just the hook sums entering the two degree-\(d\) convolution totals. The Baik–Deift–Johansson limit theorem (1999) suggests looking near \(d=4\sqrt r\), on the \(r^{1/6}\) scale, for a sum of two independent LIS lengths. It does **not** give the sign of the difference of adjacent convolutions, so I would not restrict the exact search to that window.

2. **Low degree at large indices.** Gessel’s determinant (1990) is an exact fit. With \(u_j(s)=\#\{\pi\in S_s:\operatorname{LIS}(\pi)\le j\}\),
   \[
   \sum_{s\ge0}u_j(s)\frac{z^{2s}}{(s!)^2}
   =\det\!\bigl(I_{a-b}(2z)\bigr)_{a,b=1}^{j}.
   \]
   The Catalan identity \(u_2(s)=\binom{2s}{s}/(s+1)\) gives an independent check of coefficient extraction and factorial normalization. Regev’s fixed-strip asymptotics (1981) give \(u_j(s)\sim c_j j^{2s}s^{-(j^2-1)/2}\) for fixed \(j\). This explains the exponential cancellation in the equal split, but the asymptotic equivalent alone does not determine its finite-size curvature, much less the sign after adding unequal splits.

3. **Upper edge.** There is a useful sharpening of the proposed interpolation. For \(s\ge2i\) and \(\nu\vdash i\), the hook formula gives \(f^{(s-i,\nu)}\) as a polynomial in \(s\) with leading term \(f^\nu s^i/i!\). Squaring and using \(\sum_{\nu\vdash i}(f^\nu)^2=i!\) shows that \(A(s,i)\) has leading term \(s^{2i}/i!\). Now \(A(m-1,0)=A(m,0)=1\), so the \(i=0\) summand of \(C(n)\) is exactly \(A(n+1,h)-A(n,h)\); every \(i\ge1\) summand has degree at most \(2h-2\). Hence for \(n\ge2h\), \(C(n)\) is a polynomial of **exact degree \(2h-1\)** with leading coefficient \(2h/h!>0\). Just \(2h\) consecutive exact values determine it. A negative integer value could still occur before eventual positivity sets in; I have no such value to report.
