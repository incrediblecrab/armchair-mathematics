REPORT:

No counterexample emerged. For the asymmetric extension \((1,2,3,4)/12\) in the order (upper left, upper right, lower left, lower right), the exact result is
\[
L_S(P,\rho)=s_W(P,\rho)=\frac{5(n^2+1)}{n^2+9}\qquad\text{for every real }n\ge\sqrt6.
\]
At most five dictionary sites suffice throughout. In particular, the \(n=3\) contact system is feasible at \(25/9\).

**Upper certificate.** Let \(w=v-ku\). The polygon has \(-5b\le w\le b\), and (2.1) gives \(Ew=E[uv]=0\). Thus
\[
0\le E[(b-w)(w+5b)]=5b^2-B-k^2A.
\]
Dividing by \(1+k^2\) gives the claimed upper bound on \(\min(A,B)\). Equality requires \(A=B\), support on the two rails, and upper and lower masses \(5/6\) and \(1/6\).

**Dictionary certificate.** Put \(a=(n^2-3)/12,\ L=-13/12,\ R=19/6\). The polygon is the hull of \(H(L),H(R),D(3/4),D(16/3)\). Use the five sites \(H(x),H(0),H(R),D(3/4),D(y)\):

| Range of \(a\) | \(x\) | \(y\) |
|---|---:|---:|
| \([1/4,85/26]\) | \(L\) | \(16/3\) |
| \([85/26,590/107]\) | \(L\) | unique \(y\in[49/10,99/20]\) with \(a=(18y-95)/(2(y-5)(6y-19))\) |
| \([590/107,6]\) | \(L\) | \(5+5/(3a)\) |
| \([6,\infty)\) | \(-1-1/(2a)\) | \(5+5/(3a)\) |

The second row uses a leaf root with vertex hub \(H(R)\); the third uses a lower-rail axis crossing; the fourth also uses the upper-rail normal tangency.

The masses are uniquely recoverable from the rail totals, conditional abscissa means \(m=-a/(1+a)\) and \(-5m\), and conditional variances satisfying \(5V_H+V_D=(40a+10)/(1+a)^2\): the two lower sites fix \(V_D\), then the three upper masses are determined. At \(n=3\), in the site order above, the masses are
\[
(1138/1989,\ 227/1482,\ 314/2907,\ 2/15,\ 1/30).
\]

**Force check.** With \(c=a+1/2\), assign each site cross-rail conductance budget \(g_i=p_i(au_i+c)\) on \(H\), or \(g_i=p_i(5c-au_i)\) on \(D\). Match budgets greedily in increasing abscissa order on both rails. This enforces normal balance. For each proper prefix \(I\) of either rail, add a cable across its next adjacent gap \(\Delta u\), with conductance \(F_I/\Delta u\), where
\[
F_I=\sum_{i\in I,\,j\text{ opposite}}J_{ij}(u_i-u_j)-\sum_{i\in I}p_i u_i .
\]
This enforces horizontal balance. At \(n=3\) the smallest of the three \(F_I\) is \(1/108\). Across all four parameter ranges, exact polynomial factorization and Sturm root counts certified nonnegative masses, budgets and prefix forces; the highest factor degree was six. Both moments equal the upper bound identically.

All 24 extension permutations also admitted exact five-site witnesses at each of \(n=3,4,6,8,12,24\). The unequal rail masses therefore do not obstruct dictionary redistribution in the certified family. This rules out the proposed counterexample there, not for polygons in general.
