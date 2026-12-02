REPORT:

**Stanley’s finite-variable Schur-positivity conjecture is false.** In exactly \(19\) variables, take
\[
\lambda=(36,34,\ldots,2,0),\qquad \mu=(20,18^{17},16).
\]
Every gap in \(\lambda\) is \(2\), and \(\mu\) has exactly \(19\) parts. For \(C(t)=[s_\mu]P_\lambda(x;-t)\), the exact evaluations are \(C(1)=153\) and \(C(-1)=193\). Thus
\[
\boxed{\displaystyle \sum_{d\ \mathrm{odd}}[t^d]C(t)
=\frac{153-193}{2}=-20.}
\]
At least one coefficient is negative. Since \(\binom{19}{2}=171\) is odd, this is the **even complementary-degree** sum in the hypothesis.

**Exact computation.** For the two-box family, put \(R=n-1\), \(\delta=(R,R-1,\ldots,0)\), \(\lambda=2\delta\), and \(\mu=(R+2,R^{n-2},R-2)\). Write \(C_n(t)=[s_\mu]P_\lambda(x;-t)\), \(A_n=C_n(1)\), and \(B_n=(-1)^{\binom n2}C_n(-1)\).

At \(t=1\), the given symmetrization yields \(P_{2\delta}(x;-1)=s_\delta^2\): both \(s_\delta\) and the quotient of the \(2\delta\)-alternant by the Vandermonde equal \(\prod_{i<j}(x_i+x_j)\). Write \(f^*=f(x^{-1})\) and \(d=\prod_i x_i\). Pieri gives \(d^{-R}s_\mu=h_2h_2^*-h_1h_1^*\), while \(d^{-R}s_\delta=s_\delta^*\). Hence, in the finite-variable character inner product,
\[
A_n=\|s_\delta h_2\|^2-\|s_\delta h_1\|^2
=\left(\binom n2+1\right)-n=\binom{n-1}{2}.
\]
Indeed, a horizontal two-strip on the staircase uses two distinct rows or puts both boxes in the first row; a one-strip has \(n\) choices.

At \(t=-1\), \(P_{2\delta}(x;1)=m_{2\delta}\). To reproduce \(B_n\), extract \(x^{\mu+\delta}\) from the Vandermonde times \(m_{2\delta}\). Index rows by \(k=0,\ldots,R\) in increasing staircase order. Matching a monomial exponent \(2p\) with a Vandermonde exponent \(R-j\) requires
\[
2p=k+j+\eta_k,\qquad \eta_0=-2,\quad \eta_R=2,\quad \eta_k=0\ \text{otherwise}.
\]
Both \(p\) and \(j\) must be permutations of \(0,\ldots,R\). The sign for \(B_n\) is the sign of \(k\mapsto j\); reversing the Vandermonde exponents accounts for the complementary-degree sign.

Process \(p\) in increasing order. The first pair \((k,j)\) is forced to be \((0,2)\), and the last is \((R,R-2)\). After \(m\) pairs, before the last, the two used sets have total sum exactly \(2\) above \(2\binom m2\). Relative to \(\{0,\ldots,m-1\}\), their five possible shift patterns are
\[
(2,0),\ (11,0),\ (1,1),\ (0,2),\ (0,11),
\]
where \(2\) raises the largest entry by two and \(11\) raises the largest two by one each. Start their signed counts at \((0,0,0,1,0)\). Appending unused \(k,j\) with \(k+j=2m\), counting new inversions in both lists, gives the update
\[
(a,b,c,d,e)\longmapsto(e,-a-c,-a-d,b,-c-d).
\]
After \(n-2\) updates, the fifth entry is \(B_n\): precisely that state admits the forced last pair, with positive sign. For \(n=17,\ldots,21\) this gives \(78,36,-193,121,264\), respectively. In particular \(A_{19}=153\) and \(B_{19}=-193\).

**Trend.** The transfer gives
\[
\sum_{n\ge3}B_nz^n=\frac{-z^3}{(1-z^2)(1+z+2z^2)}.
\]
Thus \(A_n\) grows quadratically, whereas \(B_n/(\sqrt2)^n\) has limsup \(1/\sqrt{14}\) and liminf \(-1/\sqrt{14}\). Both limits are approached because the characteristic root \((-1+i\sqrt7)/2\) has argument \(\phi\) irrational in units of \(\pi\): otherwise \((2\cos\phi)^2=1/2\) would be an algebraic integer. The parity test therefore certifies failure at infinitely many ranks in **each** direction, not just at \(n=19\).
