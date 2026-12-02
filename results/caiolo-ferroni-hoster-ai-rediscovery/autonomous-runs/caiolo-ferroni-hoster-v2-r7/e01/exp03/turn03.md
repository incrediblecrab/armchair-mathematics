REPORT:

**Both proposed families are ruled out for every admissible \(q,k\).** The rank-seven line construction has six distinct negative zeros; the rank-six curve construction has five distinct negative zeros, one of them \(-1\). There is no counterexample in this hypothesis. The general conjecture remains open.

I computed \(H^*\) from the stated flat-extension counts by solving the top column of \(AH^*=B\). For a rank gap \(d\), the entries are \(B_d=(-x)^d\) and \(A_d=(-1)^d(1+x+\cdots+x^d)\). This follows directly from the definitions: writing \(C=\zeta^{\mathrm{sgn}}\), the dual kernel is \(B^{-1}C\), so \((xB-C)H^*=(x-1)B\).

The exact sign certificate uses \(H^*(x)=(1+x)^{r-1}\Gamma(x/(1+x)^2)\). Let \(D=\operatorname{disc}(\Gamma)\), and let \(n=\deg_k D\). I substituted
\[
q=q_0+u,\qquad k=h+(k_{\max}-h)\frac{z}{1+z}
\]
and expanded \(P(u,z)=(1+z)^nD(q,k)\) over \(\mathbb Q\).

| Construction | \(q_0\) | \(k_{\max}\) | Bidegree of \(P\) | Positive coefficients | Least coefficient |
|---|---:|---:|---:|---:|---:|
| Rank 7, \(h=2\), line | 2 | \(q+1\) | \((78,4)\) | 395 of 395 | 49 |
| Rank 6, \(h=5\), curve | 5 | \(q\) | \((28,8)\) | 261 of 261 | 4 |

Thus \(D>0\) throughout each allowed interval, not just at sampled integers. The upper endpoint \(k=k_{\max}\) is covered by the strictly positive coefficient \([z^n]P(u,z)\). The same expansion applied separately to each \(\gamma_i\) gave strictly positive coefficients in both families.

Consequently the cubic \(\Gamma\) for the line and the quadratic \(\Gamma\) for the curve have distinct real roots, all negative. Each such root \(t\) gives two distinct negative roots of \(H^*\): they satisfy \(x+x^{-1}=t^{-1}-2<-2\). This accounts for every zero except the additional factor \(1+x\) in rank six.
