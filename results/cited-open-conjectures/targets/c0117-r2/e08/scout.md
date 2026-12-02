**I don’t know a pre-paper counterexample to Conjecture 1.3.** The classical formulas give evidence for positivity on the fixed-deficit diagonal. They also give a small exact example where a majority of the convolution mass has the proposed mixed curvature, yet the conjectured inequality holds.

1. **Insertion rates and width odds: Gessel’s determinant and total positivity.** In *Symmetric functions and P-recursiveness* (1990), Gessel gives the bounded-width counts \(C_{s,k}=\#\{\pi\in S_s:\operatorname{LIS}(\pi)\le k\}\) by
   \[
   \det\!\bigl(I_{a-b}(2t)\bigr)_{a,b=1}^{k}
   =\sum_{s\ge0}C_{s,k}\frac{t^{2s}}{(s!)^2}.
   \]
   The array for the odds test is **\(p(s,k)=C_{s,k}-C_{s,k-1}\)**. Its adjacent \(2\times2\) minors are exactly the proposed odds inequalities. Karlin’s *Total Positivity* (1968) supplies the relevant framework, but positivity for the cumulative array would not establish it for the differenced array. The edge \(m=1\) needs no rate test: with \(P_0=1\), appending the new maximum injects every width-\(k\) permutation into width \(k+1\), proving \(P_{n+1}\ge_x xP_n\).

2. **Mixed curvature: the Catalan column gives an exact control case.** By Schensted correspondence and the two-row tableau formula, \(p(s,2)=\mathrm{Cat}_s-1\) for \(s\ge1\). Thus \(L_3(2)=1\cdot13-4^2=-3\), whereas \(L_5(2)=13\cdot131-41^2=22\). At \((m,n,d)=(3,5,4)\), the split \((2,2)\) therefore contributes \(4\cdot41=164\) of the \(B=226\) mass. Nevertheless, the full coefficients, from squared tableau dimensions, are
   \[
   A=[x^4]P_2P_6=381+131=512,\qquad
   B=[x^4]P_3P_5=61+164+1=226.
   \]
   This is a majority-mixed test case with known output, **not** a counterexample. A related literature distinction is Rains’s unitary-group moment formula: \(C_{s,k}=\int_{U(k)}|\operatorname{tr}U|^{2s}\,dU\) is log-convex in \(s\) by Cauchy–Schwarz. The negative \(L_3(2)\) shows exactly why that argument cannot be transferred to exact widths.

3. **Moving deficit: the classical dimension formula gives more than a leading approximation at fixed \(r\).** For \(\mu\vdash j\) of length \(\ell\), the Frobenius dimension formula separates the first row:
   \[
   f^{(s-j,\mu)}
   =\frac{f^\mu}{j!}\,s^{\underline{j-\ell}}
      \prod_{i=1}^{\ell}(s-j-\mu_i+i),
   \]
   where the underline denotes a falling factorial. Hence for \(s\ge2j\), \(b_j(s)\) is **exactly a polynomial** of degree \(2j\), with leading coefficient \(1/j!\) since \(\sum_{\mu\vdash j}(f^\mu)^2=j!\). For fixed \(r\ge1\), put \(F(m,t)=\sum_{j=0}^r b_j(m-t)b_{r-j}(m+t)\). This is even in \(t\), and its top homogeneous part is \(2^r(m^2+t^2)^r/r!\). Consequently \(A-B=F(m,1)-F(m,0)\) has leading term \(r\,2^r m^{2r-2}/r!\): lower homogeneous parts cannot contribute at that degree because every surviving term contains \(t^2\). Thus **\(m^2(A-B)/(rB)\to1\) for every fixed \(r\)**. This proves eventual diagonal positivity at each fixed deficit, but gives no uniform threshold when \(r\) grows with \(m\).
