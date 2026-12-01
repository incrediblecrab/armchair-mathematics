REPORT:

**H2 is excluded for every integer \(m,n\ge4\).** Every rank-eight Vámos expansion in this family has seven distinct, strictly negative dual Chow zeros. Two fixed rational numbers separate the three \(\Gamma\)-zeros throughout the family.

I enumerated 231 flat count types and counted rank-selected flags using the incidence multiplicities \(\prod_i\binom{u_i}{s_i}\). The \(7\times7\) grid determines each \(\gamma_i\) exactly: descending a flag, a block changes from full to partial at most once, choosing at most three elements at that step. Two blocks of each size therefore give degree at most six in each parameter. The actual bidegree of every \(\gamma_i\) was \((5,6)\), with total degree seven.

Here is the sign certificate after shifting \(m=4+u,\ n=4+v\). Every unlisted monomial coefficient is zero.

| Polynomial | Nonzero coefficients | Least nonzero coefficient | Constant term |
|---|---:|---:|---:|
| \(\Gamma(0)\) | 32 | \(1/18\) | \(6150\) |
| \(-\Gamma(-1/9)\) | 32 | \(329/4374\) | \(1154848/729\) |
| \(\Gamma(-1/2)\) | 32 | \(301/72\) | \(5134043/8\) |
| \(\gamma_3\) | 32 | \(151/3\) | \(8971321\) |
| \(\operatorname{disc}_t\Gamma\) | 389 | \(18164197/324\) | \(32100523683965706972214800\) |

All five quantities are strictly positive on \(u,v\ge0\). The first four rows already put one cubic zero in each of \((-\infty,-1/2)\), \((-1/2,-1/9)\), and \((-1/9,0)\). Under \(H^*(x)=(1+x)^7\Gamma(x/(1+x)^2)\), each lifts to a distinct negative reciprocal pair; the seventh zero is \(-1\).

At the smallest member, \((m,n)=(4,4)\), the exact result was \(\Gamma(t)=6150+951105t+8930292t^2+8971321t^3\), independently checked by the dual augmented Chow recursion. Varying the two block sizes changes the coefficients asymmetrically but cannot cause a root collision. This supports Conjecture 7.3 without settling it for other matroids.
