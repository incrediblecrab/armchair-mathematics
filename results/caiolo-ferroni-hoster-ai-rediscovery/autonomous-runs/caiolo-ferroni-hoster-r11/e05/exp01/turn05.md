REPORT:

No counterexample was found. **Every matroid in the 88 tested rank-7 layouts and nine specified rank-9 layouts has \(r-1\) distinct negative dual Chow zeros, with no upper bound on any of the four leaf sizes.** This rules out the proposed mechanism throughout those layouts. It favors Conjecture 7.3 but does not settle the other rank-9 layouts or the conjecture in general.

Write a layout as \((a,b;s,t,u,v)\), with branch caps \(a,b\) and leaf ranks \(s,t,u,v\). Each rank-\(k\) leaf independently ranges over all \(U_{k,n}\), \(n\ge k\), and all \(\mathrm{PG}(k-1,q)\), \(q\) a prime power. At rank 7, the 88 layouts exhaust, up to swapping children, the range with leaf ranks at least 2 and strict caps
\[
\max(s,t)<a<s+t,\qquad \max(u,v)<b<u+v,\qquad \max(a,b)<7<a+b.
\]

**Rank 7 certificate.** Write \(H^*(x)=(1+x)^{r-1}\Gamma(x/(1+x)^2)\). For 42 layouts, \(\Gamma(-t)\) has signs \(+,-,+,-\) at \(t=0,1/5,1,+\infty\); for the other 46, replace \(1\) by \(2\). These strict signs exhaust the cubic degree. To certify them for unbounded sizes, I expanded the leaf flag counts in the binomial bases in \(n-k\) or \(q-2\). Across 327,176 pairs of normalized branch coefficient vectors, every required signed evaluation was nonnegative, and the base terms were strictly positive.

**Rank 9 certificates.** The table gives the three interior values of \(t\) that yield signs \(-,+,-\) for the quartic \(\Gamma(-t)\); the signs at zero and infinity are positive. \(U/P\) distinguishes the **last** leaf only.

| Layouts \((a,b;s,t,u,v)\) | Interior separators or certificate |
|---|---|
| \((4,6;2,3,4,4)\), \((5,5;3,3,3,4)\) | \(1/17,1/3,1\) |
| \((3,7;2,2,4,5)\), \((4,7;3,3,3,5)\) | \(1/17,1/3,2\) |
| \((6,6;4,4,3,5)\), \((7,7;4,4,4,4)\) | \(1/16,1/3,2\) |
| \((3,8;2,2,2,7)\) | \(U:\ 1/17,1/3,1\); \(P:\ 1/8,2/3,q/2\) |
| \((5,7;3,4,4,6)\) | \(U:\ 1/16,1/3,1\); \(P:\) coefficient inequalities below |
| \((6,8;4,5,3,6)\) | \(U:\ 1/16,1/3,2\); \(P:\) coefficient inequalities below |

The last two projective cases are where the fixed-separator search stalled. Writing \(\Gamma(y)=\sum_j g_jy^j\), I instead checked \(g_j^2-4g_{j-1}g_{j+1}\) for \(j=1,2,3\). For **all eight** choices of the other three leaf kinds in each layout, every multivariate binomial-basis coefficient of each difference was nonnegative, with strictly positive constant term. Since the \(g_j\) are positive, these strict inequalities certify four distinct negative roots. The missing common separators were not root-count failures.

The calculation used the defining incidence inversion \(H^*=K^{-1}B\), where on rank gap \(d\), \(B_d=(-x)^d\) and \(K_d=(-1)^d(1+x+\cdots+x^d)\). I counted each chain by splitting its rank sequence between direct-sum children, counting a truncation top once regardless of how often its rank repeats. As a finite check, **24,576** rank-7 assignments all had positive cubic discriminant (minimum \(163167183035930817\)); **24,576** rank-9 assignments all had exact Sturm variations \((4,0)\) at \((-\infty,0)\). Thus even independently varying the branch densities produced no candidate for a counterexample.
