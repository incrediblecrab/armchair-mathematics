> **Conjecture 1.** The \(q\)-series \(A_{\overline{\Sigma(2,3,7)}}(q)\) is given by
> \[
> A_{\overline{\Sigma(2,3,7)}}(q)=F_0(q)+\Sigma_{\overline{\Sigma(2,3,7)}}(q), \tag{7.54}
> \]
> where
> \[
> F_0(q)=\sum_{n\geq 0}\frac{q^{n^2}}{(q^{n+1};q)_n} \tag{7.55}
> \]
> is Ramanujan’s seventh-order mock theta function, and
> \[
> \Sigma_{\overline{\Sigma(2,3,7)}}(q)=
> \left[\frac{1-25E_2(q)}{48}-\frac{7}{2}q\frac{d}{dq}\right]
> B_{\overline{\Sigma(2,3,7)}}(q). \tag{7.56}
> \]

1. > For simplicity, we restrict our attention to only real values of \(q\) satisfying \(0<q<1\).

   > \(h=-\log q\) (3.22)

2. > Our next example is the same manifold \(\Sigma(2,3,7)\), but with opposite orientation. The invariant is obtained simply by changing \(h\to-h\), or equivalently, \(q\to q^{-1}\). It can also be obtained by doing \(-1\) surgery on the figure-eight knot, and one finds
   > \[
   > \tau_{\overline{\Sigma(2,3,7)}}(q)
   > =2\sum_{m\geq0}\frac{(q^{m+1};q)_{m+1}}{\gamma_q(-m)}, \tag{7.47}
   > \]
   > where we have introduced an overall \(-1\) sign for convenience.

3. > At \(z=1\), this specializes to
   > \[
   > \widehat{\tau}_{\overline{\Sigma(2,3,7)}}(q)
   > =A_{\overline{\Sigma(2,3,7)}}(q)+\frac{1}{h}B_{\overline{\Sigma(2,3,7)}}(q), \tag{7.50}
   > \]
   > where
   > \[
   > \begin{aligned}
   > A_{\overline{\Sigma(2,3,7)}}(q)
   > &=\frac{2}{(q;q)_\infty^3}
   > \sum_{k\geq0}\frac{(-1)^kq^kP_k(q)}{(q;q)_k}
   > \sum_{n\ne-k}\gamma_q(-n)\frac{k+n}{1-q^{k+n}},\\
   > B_{\overline{\Sigma(2,3,7)}}(q)
   > &=\frac{2}{(q;q)_\infty^3}
   > \sum_{k\geq0}\frac{q^{k(k+1)/2}P_k(q)}{(q;q)_k}.
   > \end{aligned}\tag{7.51}
   > \]
   > Additionally, one has
   > \[
   > B_{\overline{\Sigma(2,3,7)}}(q)=2\frac{\theta_{q^7}(q^5)}{(q;q)_\infty^4}. \tag{7.52}
   > \]

4. > \[
   > P_k(q)=\sum_{j=0}^{\lfloor k/2\rfloor}q^j
   > \begin{bmatrix}k\\2j\end{bmatrix}_q(q;q^2)_j. \tag{7.24}
   > \]

   > To derive the closed formula (7.52) for \(B_{\overline{\Sigma(2,3,7)}}(q)\), we use (7.24) and put \(k=2j+\ell\). Since
   > \[
   > \frac{1}{(q;q)_k}\begin{bmatrix}k\\2j\end{bmatrix}_q
   > =\frac{1}{(q;q)_{2j}(q;q)_\ell},\qquad
   > (q;q)_{2j}=(q,q^2;q^2)_j, \tag{B.91}
   > \]

5. > \[
   > E_\ell^{(n)}(q)=\sum_{s=1}^{\infty}s^{\ell-1}\frac{q^{s(n+1)}}{1-q^s},
   > \qquad E_2(q)=1-24E_2^{(0)}(q). \tag{3.65}
   > \]

6. > \[
   > (a;q)_n=\prod_{i=0}^{n-1}(1-aq^i),\qquad
   > (a;q)_{-n}=(aq^{-n};q)_n^{-1},\qquad n\geq0. \tag{A.1}
   > \]
   > \[
   > \gamma_q(n):=(-1)^nq^{n(n-1)/2}. \tag{A.2}
   > \]
   > \[
   > (a_1,\ldots,a_l;q)_k=\prod_{i=1}^{l}(a_i;q)_k,\qquad
   > (a;q)_{k_1,\ldots,k_l}=\prod_{i=1}^{l}(a;q)_{k_i}. \tag{A.3}
   > \]
   > \[
   > \theta_q(z):=\sum_{n\in\mathbb Z}\gamma_q(n)z^n=(q,z,q/z;q)_\infty. \tag{A.4}
   > \]


Added by a person on December 4, 2026, after reading the statement on the rendered page (arXiv:2610.24247v1, PDF pp. 50 and 51, Section 7.2.2 and Conjecture 1; the definitions (7.24) on PDF p. 46, (3.65) on PDF p. 14 and (A.1) to (A.4) on PDF p. 55). The statement tested here is the identity (7.54) between formal power series in q, coefficient by coefficient: A_{Σ̄(2,3,7)}(q) as defined in (7.51), not the full function τ̂ = A + B/h of (7.50). In (7.51) the inner sum runs over all integers n ≠ −k, γ_q(−n) = (−1)^n q^{n(n+1)/2}, and for k + n < 0 the factor (k + n)/(1 − q^{k+n}) is expanded as a power series in q by 1/(1 − q^{−s}) = −q^s/(1 − q^s) for s = −(k + n) > 0, so that every coefficient of A is a finite sum. The bracket in (7.24) is the Gaussian binomial coefficient, E_2(q) = 1 − 24 Σ_{s≥1} s q^s/(1 − q^s) by (3.65), θ_q(z) = Σ_{n∈ℤ} γ_q(n) z^n by (A.4), and B_{Σ̄(2,3,7)} may be computed either from (7.51) or from (7.52), which the paper proves equal. A counterexample is one exponent d ≥ 0 at which the coefficient of q^d in 48·(A_{Σ̄(2,3,7)} − F_0 − Σ_{Σ̄(2,3,7)}) is not zero, computed exactly in integer or rational arithmetic.
