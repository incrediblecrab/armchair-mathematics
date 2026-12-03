REPORT:

**No counterexample exists at slack seven.** For every \(1\le p\le q\) and \(n=p+q+7\), the exact unrestricted maximum is
\[
2^n w(n,p,q)=2\max\!\left\{L(q+6,3),\ (p+3)L(q+4,2)\right\}=B.
\]
Complementation covers \(p>q\) by exchanging the parameters.

**Exact certificate.** Applying the prefix test, including self-pairs, gave 300 trace types and 35,334 edges. Grouping types with identical closed neighborhoods yielded 233 classes. Exhaustive maximal-clique enumeration found **79,620 maximal cliques** and **12,446 distinct weight polynomials** \(W=\sum_{(a,S,b)}\binom pa\binom qb\). By the shifted trace reduction, every family has size at most one of these weights.

Write \(B_0=2L(q+6,3)\) and \(B_1=2(p+3)L(q+4,2)\). For every enumerated \(W\), I computed the exact binomial-basis coefficients of the indicated gap through total degree three. Here \(x,y\) range over nonnegative integers.

| Parameterization \((p,q)\) | Gap | Componentwise minima over all \(W\) |
|---|---|---|
| \((1+x,\,3+3x+y)\) | \(B_0-W\) | All 10 zero |
| \((1+x+y,\,1+3x+y)\) | \(B_1-W\) | All 10 zero |
| \((2+x+y,\,3+3x+y)\) | \(B_1-W\) | All 10 zero |
| \((3+x,\,8+3x)\) | \(B_1-W\) | All 4 zero |

Thus every coefficient was nonnegative, with one identically tight weight polynomial per region. Since \(\binom xi\binom yj\ge0\), this certifies the bounds on the **entire** regions, not just at the interpolation points. The only omitted pairs were \((1,2)\) and \((2,5)\); direct maximization gave **186** and **464**, respectively, both equal to \(B_0\).

Both bounds are attained by products with one free point. For \(B_0\), require all of a fixed \(p\)-block and at most three points of a disjoint \((q+6)\)-block. For \(B_1\), omit at most one point of a \((p+2)\)-block and include at most two of a disjoint \((q+4)\)-block. Removing the free point gives the slack-six optimum \(B/2\): any larger slack-six family would double to a slack-seven violation. This settles these two slacks, not the general conjecture.
