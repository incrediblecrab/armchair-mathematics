REPORT:

**The proposed mixed-power family cannot produce a counterexample at the specified midpoint.** For every integer \(U,V\ge0\), the three consecutive Laurent coefficients \(A,B,C\) satisfy
\[
\frac{B^2}{AC}>\frac{242}{3}.
\]
This bound is sharp: the ratio tends to \(242/3\) with \(U=2\) and \(V\to\infty\).

In the stated seed order, the lexicographically least exponents of \(D=p_{1,10}\) and \(E=p_{1,7}\) are respectively \(u=(-1,0,0,0,0,-1,0,0,0,-1)\) and \(v=(-1,0,-1,0,1,-1,0,-1,0,0)\), both with coefficient \(1\). Exact Ptolemy expansion gives the **full coefficients** of \(HD^UE^V\) at \(\alpha+Uu+Vv+i e_4\), for \(i=-1,0,1\):
\[
\begin{aligned}
A&=8(U+1),\\
B&=2(V+3)(U+V+2)(2UV+11U+7V+18),\\
C&=\tfrac14(V+2)(V+3)(V+4)(U+V+1)(U+V+2)(U+V+3).
\end{aligned}
\]
For example, \(U=V=1\) gives \((16,1216,900)\) and \(B^2-AC=1{,}464{,}256\).

**Exact sign certificate.** Set \(P=3B^2-242AC\). Taking forward differences of the displayed polynomials gives the following coefficients in the basis \(\binom{t}{k}\binom{V}{l}\), omitting \(t\) in the first two rows:

| Substitution | Nonzero coefficients | Least nonzero | Constant |
|---|---:|---:|---:|
| \(U=0\) | 7 | 70,272 | 70,272 |
| \(U=1\) | 7 | 2,880 | 259,884 |
| \(U=t+2\) | 31 | 27,648 | 673,920 |

All basis terms are nonnegative on nonnegative integers, so the positive constants certify \(P>0\) everywhere. When both powers grow, \(U\sim m^a,\ V\sim\lambda m^b\) with \(a,b,\lambda>0\), the ratio actually grows as \(\Theta(m^{\min(a,b)})\).

Thus neither mixed growth nor a finite exceptional parameter overturns log-concavity at this midpoint. This rules out the proposed certificate, not failures elsewhere in the slice or in other cluster monomials; seed independence remains unresolved.
