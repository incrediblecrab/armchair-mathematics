REPORT:
**H2 is ruled out for every integer tuple \(n_i\ge4\).** The gamma discriminant attains its minimum \(5{,}130{,}257{,}476\) at \((4,4,4,4)\). Every dual Chow polynomial in this family has five distinct, strictly negative zeros. This supports Conjecture 7.3 without settling it.

The Hall-rank flat test retained \(1,4,10,20,31,34,1\) class-count types in ranks \(0\) through \(6\). I computed \(G\) by lower-flat recursion and checked it against the flag \(h\)-vector formula at all 15 sorted tuples in \(\{4,5,6\}^4\). These determine \(G\) exactly: vertex permutations preserve it, and a flag selects at most two individual labels from each class before taking the whole class, so each \(g_j\) has degree at most two in each \(n_i\).

**Exact certificate.** After shifting \(y_i=n_i-4\), the discriminant \(D=g_1^2-4g_0g_2\) has total degree 10. All 503 nonzero monomial coefficients are positive; the smallest is \(63/2\). Its constant term therefore gives the stated minimum. At that tuple,
\[
G(t)=2685+82036t+148943t^2,\qquad
H^*(x)=2685(1+x)^5+82036x(1+x)^3+148943x^2(1+x).
\]

The gamma roots stay separated even for arbitrarily unequal class sizes. The shifted expansions of \(g_0,g_2\) have nonnegative coefficients and positive constants, as do \(-4G(-1/2)\) and \(-100G(-1/10)\), whose constants are \(4389\) and \(402917\). Thus one gamma root lies below \(-1/2\) and the other lies in \((-1/10,0)\). Each gives two distinct negative reciprocal zeros of \(H^*\) via \(t(1+x)^2=x\); the fifth zero is \(-1\).
