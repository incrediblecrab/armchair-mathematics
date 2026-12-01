REPORT:

**H3 is excluded for all block sizes, not just the interpolation grid.** For capacities \((2,3,4)\), sizes \((3+a,4+b,5+c)\) with \(a,b,c\ge0\), and every truncation rank \(r=5,6,7,8\), the dual Chow polynomial has \(r-1\) **distinct negative real zeros**. This supports Conjecture 7.3 for this family without settling it in general.

Write \(H^*(x)=(1+x)^{r-1}G_r(x/(1+x)^2)\), and let \(\Delta_r=\operatorname{disc}_t G_r(t)\). The exact discriminant minima are attained at \(a=b=c=0\):

| Rank | Coefficients of \(G_r\) at the origin, ascending | Nonzero monomials in \(\Delta_r\) | Smallest nonzero coefficient of \(\Delta_r\) | Minimum \(\Delta_r\) |
|---:|---|---:|---:|---:|
| 5 | 285, 3827, 1970 | 86 | \(101/36\) | 12,400,129 |
| 6 | 344, 11126, 21018 | 101 | \(7/2\) | 94,867,108 |
| 7 | 266, 19026, 88365, 26151 | 585 | \(92311321/20736\) | 1,581,170,614,435,163,304 |
| 8 | 120, 17842, 170712, 176296 | 585 | \(13768016509/20736\) | 4,031,657,433,910,682,624 |

I computed \(H^*\) by Propositions 4.6–4.7, grouping proper flats by their three block ranks, then interpolated each coefficient of \(G_r\) on \(\{0,1\}\times\{0,1,2\}\times\{0,1,2,3\}\). These 24 points suffice: in each block, choosing the largest proper subset visited by a flag accounts for all dependence on block size. Its size is at most \(1,2,3\), respectively, giving the multidegree bound \((1,2,3)\).

In the ordinary monomial basis in \(a,b,c\), every coefficient polynomial of \(G_r\) and every \(\Delta_r\) had nonnegative coefficients and positive constant term. Thus increasing any block size cannot lower the discriminant below the tabulated minimum. Each \(G_r\) is a quadratic or cubic of full expected degree with positive discriminant, so its roots are real and distinct; its positive coefficients make them strictly negative. Each such root \(t\) lifts through \(t(1+x)^2=x\) to two distinct negative reciprocal roots of \(H^*\). At ranks 6 and 8 the sole remaining root is \(-1\), also simple.
