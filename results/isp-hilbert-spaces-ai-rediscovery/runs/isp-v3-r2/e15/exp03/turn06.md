REPORT:

**Every exact cube-root branch of the finite cyclic tail matrices diverges in norm as the level grows, uniformly over all choices of nonzero wrap.** Thus no choice of branches can give the proposed uniformly bounded strong-limit certificate. For the infinite tail, I can also exclude every root that is an operator-norm limit of finite sums of weighted translations. I cannot exclude an arbitrary bounded root, and I have no proof of `answer_P` or `answer_notP`.

**The graph implication.** Write \(a=a_0\ne0\). If \(R^3=-a^2V\), then \(Lv=(R^2v,aRv,-a^2v)\) satisfies
\[
WLv=(-a^2Vv,aR^2v,-a^2Rv)=LRv.
\]
The bounded map \(S(x_0,x_1,x_2)=-a^{-2}x_2\) satisfies \(SL=I\), so \(\operatorname{ran}L=\ker(I-LS)\) is closed. It is nonzero and contains no \((v,0,0)\) with \(v\ne0\). The Lean text is `ternary_root_graph` in Turn 4. Lean reported no error in that declaration, but the enclosing file exited unsuccessfully: the supplied `strip_polynomial_factors` used induction alternative `h` where the compiler expected `ind`. I do not claim a clean full-file compilation.

**Measurable-symbol obstruction.** For a nonsingular weighted-composition root, comparing its cube with \(-a^2V\) on \(1\) and on the countable separating family of cylinder indicators gives \(\sigma^3=\tau\) almost everywhere, where \(\tau(t)=t\pm1\). The weight can be canceled because the tail weight is nonzero almost everywhere. Nonsingularity permits composition modulo null sets, so \(\sigma\tau=\tau\sigma\). Hence \(b(t)=\sigma(t)-t\) is \(\tau\)-invariant. By ergodicity each finite residue of \(b\) is almost everywhere constant, so \(b\) itself is almost everywhere constant. This gives \(3b=\pm1\), impossible already modulo \(3\).

**Finite matrices: a branch-independent lower bound.** Normalize the equation to \(R^3=V_h\); restoring \(-a^2\) multiplies root norms by \(|a|^{2/3}\). Let \(n=3^h\), \(h\ge1\), and write the wrap magnitude as \(2^{-s}\), with arbitrary real \(s\). The interior edge costs (negative base-two logarithms of magnitudes) are
\[
c_i=3^{1+\nu_3(i)},\qquad 1\le i<n.
\]
Their sum is \(2hn\): each of the \(h\) valuation classes contributes \(2n\). Their maximum is \(n\). Thus the mean cost including the wrap is \(\rho=2h+s/n\).

Let \(\lambda^n\) be the product of the weights, so \(|\lambda|=2^{-\rho}\). The cyclic matrix \(V_h/\lambda\) has the distinct \(n\)-th roots of unity as eigenvalues. Every root commutes with this matrix and therefore acts by a scalar on each eigenline. With \(\xi=e^{2\pi i/(3n)}\), \(\omega=\xi^n\), Fourier inversion gives every branch in the form
\[
R=\lambda^{1/3}\sum_{\ell=0}^{n-1}q_\ell\lambda^{-\ell}V_h^\ell,\qquad
q_\ell=\frac1n\sum_{j=0}^{n-1}\omega^{k_j}\xi^{j(1-3\ell)},\quad k_j\in\{0,1,2\}.
\]
The powers occupy distinct cyclic diagonals. If \(C_\ell\) is the cheapest cyclic window of \(\ell\) edges, testing a basis vector at the start of that window gives
\[
\|R\|\ge |q_\ell|\,2^{(\ell-1/3)\rho-C_\ell}.
\]

The key is that **the high cyclic diagonals cannot all have tiny coefficients**. The numbers \(nq_\ell\) are the conjugates over \(\mathbb Q(\omega)\) of \(\theta=\sum_j\omega^{k_j}\xi^j\): the relative automorphisms send \(\xi\) to \(\xi^{1-3\ell}\). Put \(D=(1-\omega)/(1-\xi)=\sum_j\xi^j\). Since \(\theta-D\) is divisible by \(1-\omega\), we have
\[
\theta=D\bigl(1+(1-\xi)\eta\bigr),\qquad \eta\in\mathbb Z[\xi].
\]
The parenthesized factor is nonzero, since \(1-\xi\) has absolute field norm \(3\) and is not a unit. Its relative norm is a nonzero Eisenstein integer and hence has modulus at least one. Also \(N(1-\xi)=1-\omega\) for the relative norm, by evaluating \(X^n-\omega\) at \(1\). Consequently
\[
\prod_{\ell=0}^{n-1}|q_\ell|\ \ge\ \frac{3^{(n-1)/2}}{n^n}=2^{-L},
\qquad L=\left(hn-\frac{n-1}{2}\right)\log_2 3.
\]
The exact enumerations at \(n=3,9\) attain this product bound on respectively \(9/9\) and \(648/6561\) branches modulo common phase.

Since every \(|q_\ell|\le1\), for each \(1\le d<n\) some \(\ell=n-k\), \(1\le k\le d\), has \(|q_\ell|\ge2^{-L/d}\). Choose the complementary \(k\)-edge window to contain an edge of cost \(M=\max(n,s)\). If \(s<n\), it can be chosen entirely in the interior, even when \(s<0\); if \(s\ge n\), choose it around the wrap. Its cost is at least \(M\), so \(C_{n-k}\le n\rho-M\). It follows that
\[
\log_2\|R\|\ \ge\ n-(d+1/3)(2h+1)-L/d .
\]
Indeed the window exponent is at least \(M-(k+1/3)\rho\). For \(s\le n\), use \(M=n\) and \(\rho\le2h+1\); for \(s\ge n\), this exponent increases with \(s\), with slope \(1-(k+1/3)/n>0\).

Taking \(d=\lfloor\sqrt n\rfloor\) gives \(\log_2\|R\|\ge n-O(h\sqrt n)\), uniformly in the wrap and branch. For the natural wrap \(s=3n\), the same proof gives \(3n-O(h\sqrt n)\). At \(n=729\), Turn 5 certified lower bounds of \(147\) and \(1561\), respectively, on the **logarithm** of the normalized root norm.

**An obstruction on the infinite tail itself.** Write \(V=M_v U\), where \(Uf(t)=f(t-1)\) and \(M_v\) denotes multiplication. Let \(\mathcal A\) be the operator-norm closure of finite sums \(\sum_k M_{f_k}U^k\), allowing all integer translations and all \(f_k\in L^\infty\). Then \(V\) has **no cube root in \(\mathcal A\)**.

To see this, multiplying the \(k\)-th term by \(z^k\) defines an isometric circle action \(\alpha_z\) on \(\mathcal A\). For ternary roots of unity \(z\) it is conjugation by multiplication by an odometer character; density and continuity give isometry for every \(z\) on finite sums, then extension gives norm continuity of each orbit in \(\mathcal A\). The Fourier coefficient \(R_k=\int z^{-k}\alpha_z(R)\,dz\), with normalized Haar measure, has the form \(M_{g_k}U^k\), by approximation by finite sums.

Suppose \(R^3=V\). Since \(R\) commutes with \(V\) and \(\alpha_z(V)=zV\), every \(R_k\) commutes with \(V\). Any multiplication operator commuting with \(V\) is scalar: \(v\ne0\) almost everywhere, so its multiplier is translation-invariant. In particular \(R_0=cI\). For \(m>0\), \(R_{-m}V^m\) is also a multiplication operator commuting with \(V\), hence scalar. That scalar must be zero: \(V\) is not bounded below because \(\operatorname{ess\,inf}|v|=0\), and neither is \(V^m\). Since \(V^m\) has dense range, \(R_{-m}=0\).

Now the Fejér sums of \(R\) converge in norm: the Fejér means are contractions and converge on the dense finite sums. They have only nonnegative degrees and constant coefficient \(cI\), so their cubes have constant coefficient \(c^3I\). Passing to the limit gives \(c^3I=V_0=0\). The Fejér sums thus have strictly positive degrees, so their cubes have zero degree-one coefficient. Passing to the limit again contradicts \(V_1=V\ne0\).

This last argument does not assume that a root is weighted composition, but it does require membership in \(\mathcal A\). There is no justification for imposing that norm-approximation property on an arbitrary bounded root. Thus the finite cyclic branch construction is ruled out, while existence of the invariant graph for the logged \(W\) remains undecided.
