REPORT:

No counterexample emerged. **An independent exact cover rejected every parameter box outside the joint residue for \(1\le L\le1800\).** I did not retrieve a forest matching the recorded SHA-256, so this verifies the exclusion by a different computation; it does not authenticate the turn-11 roots or their rounding.

At fixed \(L\), the stated necessary inequalities give exactly
\[
\lfloor2L\rfloor+2\le n\le\lceil L(L+1)\rceil,\qquad
n-1\le m\le\lceil L(L+1)\rceil-1,\qquad m/L-1<t\le L.
\]
I imposed \(n\ge11\) only when \(L\le57/16\). Thus at \(L=57/16\) the required orders are \(11,\ldots,17\), while \(9,10\) enter immediately above it. At \(L=10\) the orders are \(22,\ldots,110\); at \(L=1800\) they are \(3602,\ldots,3241800\).

| Independent cover | Roots | Splits | Rejecting leaves | Unresolved |
|---|---:|---:|---:|---:|
| \(1\le L\le10\), outside residue | 4,598 | 25,970 | 30,568 | 0 |
| \(10\le L\le1800\) | 9 | 3,930 | 3,939 | 0 |

The low roots enumerate every admissible integer \((n,m)\) stratum. The high roots use closed boxes in \((1/L,t/L,L/n)\): the trace bound gives \(t/L>1-\sqrt{2/L}>1/2\), and \(n>2L+1\) gives \(0<L/n<1/2\). Both covers include \(L=10\). The analytic cutoff inequalities also passed with \(L\ge1568\), giving an overlap of width \(232\) at the upper seam.

**Projection audit.** Both projection rules in the replacement cover follow from one whole-box inequality. Put \(p=\|Pw\|^2\). If \(t\ge\ell>0\), \(C\succeq-sI\), and \(w^\top Cw\le u\), then the spectral decomposition gives
\[
\ell p-s(1-p)\le w^\top Cw,\qquad
p\le\min\!\left(1,\frac{u+s}{\ell+s}\right).
\]
The same certified \(s\) is used on both sides; no monotonicity assumption about a rounded ratio is needed. The high-range rule applies this argument to \(C/L\).

The two rules differ in how they obtain \(s\). For a spectral tail of length \(k\), sum \(-Z\), and square sum \(U\), Cauchy–Schwarz on the other \(k-1\) entries gives \((ka-Z)^2\le(k-1)(kU-Z^2)\) for each entry \(-a\). The first rule uses the tail of \(A\), since \(\lambda_{\min}(C)\ge\lambda_{\min}(B)\ge\lambda_{\min}(A)\). The second uses the tail of \(C\) directly: writing \(\theta=\lambda_1(C)\), \(\alpha=\delta/t\), and \(\mu=w^\top Bw\), its exact inputs are
\[
Z=\theta+t-\alpha,\qquad U=2(m-\delta)+2\alpha\mu+\alpha^2-\theta^2-t^2.
\]
The computation used an upper endpoint for \(U\) and a lower bound for \(|Z|\) in the radicand. Square roots were enclosed by integer square roots on rational grids, rounding lower bounds down and upper bounds up; iterated upper bounds on \(p\) were rounded up. These were box inequalities, not tests at representative points.

The evidence favors the conjecture. The independent computation closes the interval complement; the finite residue remains covered by the separately reported census. **The outstanding audit item is the identity and validity of the historical forest, not an uncovered box or a candidate graph.**
