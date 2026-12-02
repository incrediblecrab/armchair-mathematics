REPORT:

**No counterexample exists in the proposed family.** For every integer pair \(m,n\ge 4\), the rank-8 doubled Vámos free expansion with block sizes \((m,m,n,n)\) has **seven distinct negative dual Chow zeros**. The same three rational intervals isolate the roots of its gamma cubic for every pair. This rules out the hypothesis, not counterexamples among other matroids.

**Exact computation.** Write
\[
H^*_{m,n}(x)=(1+x)^7R_{m,n}\!\left(\frac{x}{(1+x)^2}\right).
\]
The flat test in the question retained \(1,4,10,20,35,52,58,50,1\) types in ranks \(0\) through \(8\). For a rank difference \(d\), set \(B_{ba}=(-x)^d\) and \(D_{ba}=(-1)^d(1+x+\cdots+x^d)\). These give \(H^*=D^{-1}B\) directly from the definitions: the dual kernel is \(K=B^{-1}\zeta^{\rm sgn}\), so \(B(-\overline K)=(xB-\zeta^{\rm sgn})/(x-1)=D\). I solved the triangular system with downward multiplicities \(\prod_i\binom{a_i}{b_i}\). For example,
\[
R_{4,4}(t)=6150+951105t+8930292t^2+8971321t^3.
\]

**Certificate for all parameters.** Each coefficient of \(R\) has degree at most six separately in \(m,n\): along a descending chain, each block passes from full to partial at most once, contributing one size-dependent binomial of lower index at most three. There are two blocks of each size. Thus the incidence solves on \(4\le m,n\le10\) determine the cubic symbolically by forward differences.

For \(t=p/q\), the table gives the exact constant, minimum, and maximum of the 49 coefficients of \(q^3R_{m,n}(p/q)\) in the basis \(\binom{m-4}{i}\binom{n-4}{j}\), \(0\le i,j\le6\).

| \(t\) | Constant | Minimum | Maximum |
|---|---:|---:|---:|
| \(-1\) | \(-985984\) | \(-1420779\) | \(0\) |
| \(-1/2\) | \(5134043\) | \(0\) | \(11544652\) |
| \(-1/12\) | \(-28139737\) | \(-74670758\) | \(0\) |
| \(0\) | \(6150\) | \(0\) | \(15901\) |

Every basis element is nonnegative on the integer parameter domain, and the constant basis element is \(1\). Hence the signs are strictly \(-,+,-,+\) for **every** \(m,n\ge4\). The cubic has one root in each of \((-1,-1/2)\), \((-1/2,-1/12)\), and \((-1/12,0)\). Each such root \(t\) gives two distinct negative reciprocal solutions of \(x/(1+x)^2=t\); the seventh zero is \(-1\).
