REPORT:

The fixed-total-gap test certifies the entire rank-7, \(d=25\) layer. For every strictly increasing \(I,J\) of length 7, with \(S=\sum I+\sum J\), the coefficient \([x^{S-25}a^{25-p}b^p]\det[P_{i+j}]_{i\in I,j\in J}\) is **strictly positive** for every \(0\le p\le25\). There is no counterexample in this layer; the full conjecture remains open.

For \(I=(0,\ldots,6)\), I extracted \([z^{25}t^p]\det[P_{i+j}(1;z,zt)]\) from (8.1) at all 66 increasing \(J\) with \(\sum J\le29\). Dividing by \(\Delta(J)\) and interpolating in the elementary symmetric monomials of weighted degree at most 8 recovered each quotient \(F_p\) exactly, with common denominator 5760.

**The first possible cutoff, \(N_0=8\), worked for all 13 splits \(0\le p\le12\).** Over all 3,003 vectors \(\beta\) with \(|\beta|=8\), the exact tail minimum was
\[
\min_{\beta,\;0\le h\le8}\Delta_N^h W_{\beta,p}(8)=105\binom{25}{p}>0.
\]
At \(p=12\) this minimum was \(546031500\). All 3,432 gap vectors with \(N<8\) were positive for every split; at \(p=12\) their minimum was \(176067803745323/180\), attained at \(J=(0,1,2,3,4,5,6)\).

In fact, **all 83,655 gap-Newton coefficients** \(A_{\alpha,p}\) tested (\(|\alpha|\le8,\ 0\le p\le12\)) were strictly positive. Thus the Newton expansion alone certifies \(F_p(g)\ge F_p(0)>0\) for every nonnegative integer gap vector, without the tail test. Symmetry supplies the remaining splits, and the same-\(S\) Littlewood–Richardson reduction extends the certificate to arbitrary row indices.
