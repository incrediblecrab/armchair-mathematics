REPORT:
Neither `answer_P` nor `answer_notP` is proved. I obtained a quantitative obstruction to the proposed separator argument. At conductor \(d=3^m\), the lower bound furnished by the product of separators and its operator norm is **at most** \(\exp(-\kappa d+o(d))\), where \(\kappa=0.8277\ldots>\log 2\). Cylinder cancellation gives an upper bound of order \(\exp(-(\log 2)d+o(d))\). These rates are compatible. Moreover, the exponent \(\log 2\) is sharp for cylinder cancellation if one uses algebraic independence but not the kernel equation.

**The finite-level comparison.** Write \(B=U^*\), let \(G_m\) be the \(d\) characters of conductor dividing \(d\), and define
\[
\sigma_m(y)=\inf_{\sum_r(|u_r|^2+|v_r|^2)=1}
 \left\|\sum_{r\in G_m}M_r(u_r y+v_r By)\right\|.
\]
For \(C_i=i+d\mathbb Z_3\), finite Fourier inversion gives the exact formula
\[
\sigma_m(y)^2=\min_{i<d}\lambda_{\min}
 \mathbb E\!\left[
 \begin{pmatrix}|y|^2&\bar y By\\ \overline{By}\,y&|By|^2\end{pmatrix}
 \,\middle|\, C_i\right].
\]
Indeed, the two coefficient families transform unitarily into arbitrary cylinder functions \(f,g\) with \(\|f\|_2^2+\|g\|_2^2=1\), and the quadratic form for \(\|fy+gBy\|_2^2\) splits over the cylinders.

The proposed bounded functions \(f=By/(1+|y|+|By|)\), \(g=-y/(1+|y|+|By|)\) give \(\sigma_m(y)\to0\): their cylinder conditional expectations converge almost everywhere, stay bounded, and hence give residuals tending to zero in \(L^2\) by dominated convergence. Their combined coefficient norm tends to a positive limit for \(y\ne0\). There is also a rate not requiring any approximation theorem: take \(f=0,\ g=\sqrt d\,1_{C_{d-1}}\). On this cylinder the normalized weight of \(B\) has magnitude at most \(2^{1-d}\), so
\[
\sigma_m(y)\le \sqrt d\,2^{1-d}\|1_{C_0}y\|_2. \tag{1}
\]

**Size of the separator certificate.** Suppose \(0\ne y\in\ker A^*\). Index the trivial character by \(1\), and put
\[
\Phi_m=\prod_{s\ne1}A_s,\qquad R_m=\prod_{s\ne1}(A_s-A_1).
\]
On \(\operatorname{span}\{y,By\}\), \(\Phi_m=R_m\), since the factors commute and \(A_1\) vanishes there. Applying the rotated separator for the largest coefficient pair gives
\[
\sigma_m(y)\ \ge\ L_m(y):=
\frac{\min_{|u|^2+|v|^2=1}\|R_m(uy+vBy)\|}
     {\sqrt d\,\|\Phi_m\|}.
\]
This is positive: \(B\) is injective and quasinilpotent, so \(y,By\) are independent, and each polynomial difference is \(B\) times an invertible polynomial in \(B\). The issue is the size of \(L_m(y)\).

Write \(d_j=3^j\) and
\[
h(n)=\sum_{k\ge1}2\cdot3^{k-1}\lfloor n/3^k\rfloor .
\]
Then \(\|B^n\|=2^{-h(n)}\): an interval of \(n\) successive integers contains at least \(\lfloor n/3^k\rfloor\) multiples of \(3^k\), with all minima attained on the interval starting at \(1\). In particular \(h(d_j)=2j d_j/3\), and \(D_j^*=2^{h(d_j)}B^{d_j}\).

For a **lower** estimate on \(\|\Phi_m\|\), let \(N=d-1,\ K=N/2\). In the product of \(N\) factors extract the coefficient of degree \(n=2\sum_{j=m}^{m+K-1}d_j\). Its ternary digit sum is \(N\), so any representation by \(N\) powers of three has no carries and uses exactly two of each indicated power. All those powers are fixed by every character in \(G_m\). Since \(h(n)=2\sum_{j=m}^{m+K-1}h(d_j)\), this gives
\[
\|\Phi_m\|\ge \frac{N!}{2^K}\left(\frac{m!}{(m+K)!}\right)^{2/p}.
\]
Coefficient extraction is contractive: for a polynomial, average its gauge rotations against the desired character at a conductor larger than its degree, then pass to norm limits for the series. Stirling's formula and \(\|B^d\|=d^{-\alpha d}\) now give
\[
\log\frac{\|\Phi_m\|}{\|B^d\|}
\ge [\alpha+(\alpha+\tfrac12)\log 2]d+o(d). \tag{2}
\]

For an **upper** estimate on \(\|R_m B\|\), put \(\lambda=\tfrac23(m-1+1/m)\), \(b=d/3+2d/(3m)\). The floor formula gives \(h(t)\ge\lambda t-b\): retain the terms \(k<m\) and \(1/m\) of the term \(k=m\), then use \(\lfloor x\rfloor\ge x-1\). In each difference factor, extract its linear term \((z-1)B\), where \(z\) runs through the nonidentity \(d\)-th roots. All terms with \(j\ge m\) cancel, and \(|(z^{d_j}-1)/(z-1)|\le d_j\). Thus, extracting \(B^d\) from \(R_mB\), using \(\prod_{z\ne1}|z-1|=d\), and bounding each remaining monomial \(B^t\) by \(2^{b-\lambda t}\), gives
\[
\|R_m B\|\le d\,\|B^d\|\,2^b
\left(1+\sum_{j=1}^{m-1}d_j\,2^{h(d_j)-\lambda(d_j-1)}\right)^N .
\]
The sum is \(o(1)\). Indeed, the negative of its exponent is
\(\tfrac23[d_j(m-1-j+1/m)-(m-1+1/m)]\). For \(j\le m/2\) this is at least \(m d_j/15\) for large \(m\); for \(j>m/2\) it is at least \(\tfrac23(3^{m/2}/m-m)\). Consequently
\[
\log\frac{\|R_m B\|}{\|B^d\|}\le \tfrac13(\log 2)d+o(d).
\]
Testing the minimum in \(L_m(y)\) at \((u,v)=(0,1)\) and using (2) proves, for each fixed hypothetical kernel vector,
\[
L_m(y)\le \|y\|\exp(-\kappa d+o(d)),\qquad
\kappa=\alpha+(\alpha+\tfrac16)\log 2>\log 2.
\]

**Why algebraic independence does not improve (1).** There is an explicit vector, not asserted to be in the kernel, with \(\sigma_m(y)\asymp 2^{-d}\). For ternary digits \(a_j\) take \(t(a)=\sum_{j\ge0}a_j3^{-j-1}\) and \(y=1+t\). On each nonterminal cylinder, \(t\) is uniform on an interval of length \(1/d\), and \(t(a+1)-t(a)=\eta=-1+4\cdot3^{-k-1}\), where \(k<m\) is the number of trailing twos. Thus \(|\eta|\ge1/3\), and \(By/y\) is the constant normalized weight times \(1+\eta/(1+t)\). Its derivative in \(t\) has magnitude at least \(2^{1-d/3}/12\). By the independent-copy formula for variance, its conditional variance is therefore at least a constant times \(2^{-2d/3}/d^2\). On the terminal cylinder, the next digit gives each sign of the weight \(2^{1-d}\) with probability \(1/3\); the ratio \(y(a+1)/y(a)\) is at least \(1/2\). The conditional variance there is at least a constant times \(2^{-2d}\).

Since \(y\ge1\) and \(|By/y|\le2\), the least Gram eigenvalue on each cylinder is at least \(\operatorname{Var}(By/y\mid C_i)/5\): drop the factor \(y^2\) in the quadratic form and use determinant divided by trace. The exact finite-level formula gives \(\sigma_m(y)\gtrsim 2^{-d}\), and (1) gives the matching upper bound since \(y\le2\). In particular all these finite families are independent.

This rules out a rate contradiction from the **global operator norm of the product separator** and cylinder cancellation alone. It does not rule out a sharper estimate on the actual residuals, or faster cylinder cancellation forced specifically by \(A^*y=0\). I did not establish either on one fixed kernel vector, so the kernel question and both Lean targets remain unresolved.
