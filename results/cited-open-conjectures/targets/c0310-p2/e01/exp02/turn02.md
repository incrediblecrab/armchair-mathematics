REPORT:
**No counterexample on the specified grid.** All 928 mixed coefficients were strictly positive: for each \(k=1,\ldots,8\), all 116 consecutive minors with \(12\le r\le40\) and \(s\in\{0,1,4,12\}\) had a positive coefficient of \(a^k b^{r(s+r-1)-k}\).

From (8.1), I used \(f_n(t)=P_{n+1,1}(t,1)=\prod_{h=1}^n(ht+n+1-h)\) and computed \(H(r,s)=\det[f_{s+i+j}(t)]_{0\le i,j<r}\) by Desnanot–Jacobi condensation modulo \(t^9\). Every coefficient division was exact, and every intermediate minor matched both the factorial constant term and the harmonic linear-coefficient formula.

Writing \(c_k=[t^k]H(r,s)\), the smallest successive ratio on the grid occurred at \((r,s,k)=(12,0,8)\):
\[
\frac{c_8}{c_7}
=\frac{1059743845279843101321057534935210489175391}
       {28574579750583061808008265395053374704480}>37.
\]
Thus the proposed search is exhausted, and symmetry in \(a,b\) gives the same signs at the opposite edge. The evidence supports the conjecture on these coefficients; it does not settle the interior coefficients or nonconsecutive minors.
