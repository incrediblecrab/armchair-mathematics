REPORT:

Neither `answer_P` nor `answer_notP` is proved. I tested the Volterra operator by finite sections. For one explicit envelope the finite maxima converge to \(1/\sqrt2\), ruling it out as a counterexample. In contrast, **every exponentially decreasing envelope gives limit zero for the same operator**. Thus even testing all exponential tail rates would miss its noncyclic vectors.

Take \(H=L^2[0,1]\), \(u=1\), and \(Vf(t)=\int_0^t f(s)\,ds\). Cauchy–Schwarz gives \(\|V\|\le 1/\sqrt2\). Since \(V^ju=t^j/j!\), \(u\) is cyclic and \(E_m\) consists of the polynomials of degree at most \(m\).

**An envelope with positive limit.** Let \(x=\sqrt2\,\mathbf1_{[1/2,1]}\) and \(b_m=\operatorname{dist}(x,E_m)\). Every \(p(V)x\) vanishes on \([0,1/2)\), and the constant polynomial \(p=1/\sqrt2\) attains residual \(1/\sqrt2\). Thus \(B_n(x)=1/\sqrt2\) for every \(n\ge1\). This is also an upper bound on all of \(K_b\): for any unit \(y\), the best constant multiple of \(y\) has coefficient of modulus at most one, and its residual is \(\operatorname{dist}(y,\mathbb C u)\le b_0=1/\sqrt2\) when \(y\in K_b\).

The envelope is explicit. Write \(e_j(t)=\sqrt{2j+1}\,P_j(2t-1)\) for the normalized shifted Legendre basis and \(c_k=4^{-k}\binom{2k}{k}\). The constant coefficient of \(x\) is \(1/\sqrt2\), and its positive even coefficients vanish. Integrating \(P_{2k+1}\) on \([0,1]\) gives
\[
 |\langle e_{2k+1},x\rangle|^2
 =\frac{(c_k+c_{k+1})^2}{2(4k+3)}
 =\frac{c_k^2-c_{k+1}^2}{2}.
\]
Telescoping gives \(b_m=c_{\lceil m/2\rceil}/\sqrt2\). Since \(c_k=\prod_{j=1}^k(1-1/(2j))\le(k+1)^{-1/2}\), we have \(b_{n^4}\le n^{-2}\).

Let \(y_m\) be the normalized orthogonal projection of \(x\) onto \(E_m\). For \(j\le m\) its squared tail is \((b_j^2-b_m^2)/(1-b_m^2)\le b_j^2\), so \(y_m\in K_b\). Also \(\|x-y_m\|^2=2(1-\sqrt{1-b_m^2})\le2b_m^2\). Every admissible polynomial satisfies \(\|p(V)\|\le n\), so \(B_n\) is \(n\)-Lipschitz. Consequently the finite maxima satisfy
\[
 \frac1{\sqrt2}-\frac{\sqrt2}{n}
 \ \le\ \max_{y\in K_b\cap E_{n^4}}B_n(y)
 \ \le\ \frac1{\sqrt2}.
\]

**An exact finite maximum.** At \(n=2\), \(m=5\) already satisfies \(b_5=5/(16\sqrt2)<1/4\), and the maximum is exactly \(1/\sqrt2\). Set
\[
 a=(-2\sqrt7+i\sqrt{53})/18,\qquad
 g=(\sqrt3/2)e_1+a e_3,\qquad y=(u+g)/\sqrt2.
\]
Since \(|a|=1/2\), the tails of \(y\) at indices \(0,1,2\) equal \(b_0,b_1,b_2\), and all higher tails vanish. To check the residual using only the corner, Legendre integration gives \(Ve_0=e_0/2+e_1/(2\sqrt3)\) and, for \(j\ge1\),
\[
 Ve_j=\frac{e_{j+1}}{2\sqrt{(2j+1)(2j+3)}}-
       \frac{e_{j-1}}{2\sqrt{(2j+1)(2j-1)}}.
\]
Multiplying gives \(\langle u-g,V^k(u+g)\rangle\) for \(k=0,1,2\), respectively, as
\[
 0,\qquad \tfrac12-\tfrac12,\qquad
 \tfrac16-\tfrac14+\tfrac7{90}-\frac{\operatorname{Re}a}{20\sqrt7}=0.
\]
Hence the residual \(u-y/\sqrt2=(u-g)/2\) is orthogonal to the entire degree-two Krylov span. Its norm is \(1/\sqrt2\), attaining the upper bound.

**Why exponential envelopes miss it.** If \(b_j\le C\rho^j\) with \(\rho<1\), every \(f\in K_b\) has Legendre coefficients bounded by \(C\rho^{j-1}\) for \(j\ge1\). Such an \(f\) is analytic on a neighborhood of \([0,1]\): choose \(\rho<s<1\). The Legendre generating function \((1-2zw+w^2)^{-1/2}\) has no denominator zero for \(z\in[-1,1]\), \(|w|\le s\), and by compactness this persists on a complex neighborhood of the interval. Cauchy's estimate there bounds \(P_j(z)\) by a constant times \(s^{-j}\), giving locally uniform convergence of the Legendre expansion.

Every nonzero such \(f\) is cyclic for \(V\). Let \(d\) be its vanishing order at zero, \(\alpha=f^{(d)}(0)\ne0\), and \(h=f^{(d+1)}\). The operator \(A=\alpha I+C_h\), where \(C_hv(t)=\int_0^t h(t-s)v(s)\,ds\), commutes with \(V\) by convolution and is invertible: iterating the integral gives \(\|C_h^k\|\le\|h\|_\infty^k/k!\), so the inverse series converges. Now \(Au=f^{(d)}\) and \(V^dAu=f\). The range of \(V^d\) is dense because it contains every smooth compactly supported function on \((0,1)\), by integrating its \(d\)-th derivative. Thus \(V^dA\) has dense range and carries the dense orbit span of \(u\) onto the orbit span of \(f\). This proves cyclicity.

It follows that \(B_n\downarrow0\) pointwise on each exponential \(K_b\), since every fixed polynomial is eventually admissible. The convergence is uniform by continuity, monotonicity, and compactness of \(K_b\) (its uniformly vanishing tails give total boundedness, and it is closed). The missing step for the general problem is precisely the envelope quantifier: this computation finds a detecting envelope for \(V\), not for an arbitrary operator, and zero limits on the exponential envelopes do not certify a counterexample.
