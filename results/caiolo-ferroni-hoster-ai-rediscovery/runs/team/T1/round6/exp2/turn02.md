REPORT:
**No counterexample in H2.** All 60 parameter choices produced distinct dual Chow polynomials, and every rank-\(r\) polynomial had \(r-1\) **distinct, strictly negative** zeros. This excludes the full specified range, not quadratic level sets of arbitrary rank or matroids in general.

Write \(H^*(x)=(1+x)^{r-1}G(x/(1+x)^2)\). At each rank, the following rational cuts separate the zeros of **every** \(G\), across both quadratic forms, both levels, and all allowed radical dimensions. With \(-\infty\) and \(0\) as endpoints, the signs alternate strictly, certifying one zero in each interval. Each gamma zero gives two negative reciprocal zeros of \(H^*\); for even \(r\), the remaining zero is \(-1\).

| Rank | Common cuts, left to right |
|---:|---|
| 7 | \(-2,-1/4\) |
| 8 | \(-1,-1/4\) |
| 9 | \(-4,-1/2,-1/8\) |
| 10 | \(-2,-1/2,-1/8\) |
| 11 | \(-4,-1,-1/4,-1/8\) |
| 12 | \(-2,-1/2,-1/4,-1/8\) |
| 13 | \(-8,-2,-1/2,-1/4,-1/8\) |
| 14 | \(-4,-1,-1/2,-1/4,-1/16\) |

I counted all hyperplane walks by restricted quadratic type **before** filtering for flats. The normalized multiplicities summed to the Gaussian binomial at every codimension, and direct binary elimination agreed with every level-set span test. Propositions 4.6–4.7 and the flag formula of Theorem 4.9 agreed coefficient by coefficient in all 60 cases.

For example, the split form at \((h,t,c)=(2,3,1)\) omits all seven nonzero radical points. Its 48 columns give
\[
H^*(x)=117180(1+x^6)+2524371(x+x^5)+12575479(x^2+x^4)+20909399x^3.
\]
Across all eight rank-7 cases, the exact minima were \(\min G(-2)=6022474\) and \(\min[-64G(-1/4)]=8083499\).

Switching from level zero to level one moved some ordered gamma zeros toward zero and others away in **10 of 30** matched pairs. Those opposing shifts never destroyed the common separation. The evidence favors Conjecture 7.3 in this family; the general conjecture remains open.
