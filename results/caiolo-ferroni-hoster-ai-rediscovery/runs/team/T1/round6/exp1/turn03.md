REPORT:

**H1 is ruled out.** For every \(5\le k\le10\), both \(r=2k-2\) and \(r=2k-1\), and every independently chosen integer vector \(m_i\ge2\), the dual Chow polynomial has **\(r-1\) distinct negative zeros**. This excludes the entire proposed family, not just the sampled sizes or the limits where some lines grow. It supports Conjecture 7.3 without settling it.

I computed all **102 mixed-difference polynomials** \(C_j\) by Propositions 4.6–4.7, grouping proper lower intervals as products of Boolean lattices and three-point lines. Independently, I used the Möbius chain formula of Theorem 4.1 with all sizes equal to \(2+t\), interpolated in \(t\), and divided the coefficient of \(t^j\) by \(\binom{k}{j}\). Both computations certified the following common cuts.

**Exact sign certificate.** Put \(d=\lfloor(r-1)/2\rfloor\) and \(p_j(y)=C_j(-y)\). Each table entry lists exponents \(a\) for the interior cuts \(y=2^a\), in increasing order.

| \(k\) | \(r=2k-2\) | \(r=2k-1\) |
|---:|:---|:---|
| 5 | −5, −1 | −6, −2, 1 |
| 6 | −6, −3, −1 | −7, −4, −2, 1 |
| 7 | −8, −4, −2, 0 | −9, −5, −3, −1, 2 |
| 8 | −9, −6, −3, −2, 0 | −10, −6, −4, −2, −1, 2 |
| 9 | −11, −7, −4, −3, −1, 1 | −12, −7, −5, −3, −2, 0, 2 |
| 10 | −12, −8, −5, −4, −2, −1, 1 | −13, −8, −6, −4, −3, −1, 0, 3 |

At \(0\), the listed cuts, and \(+\infty\), **every** \(p_j\) had strict signs \(+,-,+,\ldots,(-1)^d\), checked by integer arithmetic. For example, at \((k,r)=(5,8)\), the minima over all six rows of \(p_j(0),-32^3p_j(1/32),\,2^3p_j(1/2),\,[z^3]C_j\) were respectively **\(6,183405,1875,2157\)**. Since
\[
G(-y)=\sum_{j=0}^k e_j(m_1-2,\ldots,m_k-2)\,p_j(y),
\]
the weights are nonnegative and \(e_0=1\). Thus the strict signs persist for every size vector, giving one simple gamma zero in each of the \(d\) separated intervals in the variable \(y=-z\). Each \(z<0\) yields two distinct negative reciprocal zeros of \(H^*\); the only remaining zero is a single \(-1\) when \(r\) is even.

**Trend:** Increasing even one line size, holding the others fixed, moves every gamma zero strictly farther from zero. For \(i<j\), all **400** pairwise Bézout matrices for \((p_j(u)p_i(v)-p_i(u)p_j(v))/(u-v)\) were positive definite: all **2,680** leading principal minors were positive, the smallest being **524**. Hence \(W(p_i,p_j)=p_i p_j'-p_i'p_j>0\) on the real axis. To see the effect on actual sizes, write \(G(-y)=A(y)+tB(y)\) for one excess \(t=m_i-2\). In \(W(A,B)\), the coefficient of \(W(p_a,p_b)\) for \(a<b\) is \(e_a e_{b-1}-e_{a-1}e_b\), using the elementary symmetric functions of the other excesses and zero outside their index range. These coefficients are nonnegative by log-concavity, and the coefficient for \((a,b)=(0,1)\) is one. Thus at each zero, \(dy/dt=W(A,B)/(A'+tB')^2>0\): the roots move, but cannot collide.
