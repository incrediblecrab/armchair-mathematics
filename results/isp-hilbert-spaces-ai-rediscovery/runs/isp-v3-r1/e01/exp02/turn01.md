REPORT:

For every cyclic contraction \(T\) whose adjoint has no eigenvalues, there are explicit weights \(w_j\uparrow\infty\) for which **every nonzero vector of finite weighted energy is cyclic**. Thus the limiting maximum is zero on every nonempty \(K_C\) for these weights, even when \(T\) has a nontrivial invariant subspace. Neither Lean theorem is established.

Let \(e\) be the cyclic unit vector. Gram–Schmidt on its orbit gives \(e_j=p_j(T)e\), where \(p_j(z)=\sum_{k=0}^j a_{jk}z^k\). Set
\[
b_j=\sum_{k=0}^j |a_{jk}|2^k,\qquad
w_j=4^j\bigl(1+\max_{i\le j}b_i\bigr)^2.
\]
If \(x=\sum_j x_je_j\) has finite weighted energy, Cauchy–Schwarz gives
\[
\sum_j |x_j|b_j
\le \Bigl(\sum_j w_j|x_j|^2\Bigr)^{1/2}
    \Bigl(\sum_j4^{-j}\Bigr)^{1/2}<\infty.
\]
Consequently \(f(z)=\sum_j x_jp_j(z)\) can be rearranged into an absolutely convergent power series on \(|z|\le2\). The same absolute convergence at \(T\), since \(\|T\|\le1\), gives \(f(T)e=x\).

For \(x\ne0\), \(f\) is not identically zero. Factor out its finitely many zeros in \(|z|\le3/2\), with multiplicity, writing \(f=qg\). Both \(g\) and \(1/g\) have Taylor series converging in operator norm at \(T\), so \(g(T)\) is invertible. Also \(q(T)\) has dense range: its adjoint is a nonzero scalar times a product of injective factors \(T^*-\bar\lambda I\). Hence \(f(T)\) has dense range. By commutation, the orbit span of \(x\) is the image under \(f(T)\) of the dense orbit span of \(e\), so \(x\) is cyclic.

The conclusion about maxima does not require regularization. Each \(d_n(x)\) is upper semicontinuous, being an infimum over polynomials \(p\) of degree \(<n\) of the continuous functions \(\|e-p(T)x\|\). On \(K_C\), the \(d_n\) decrease pointwise to zero by cyclicity. For each \(\delta>0\), their \(\delta\)-superlevel sets in \(K_C\) are nested closed sets with empty intersection. Compactness makes one of them empty, proving \(\max_{K_C}d_n\to0\). The same argument applies to the stated decreasing profiles \(r_n\).

The dependence on the weights is genuine. Take \(T\) to be multiplication by \(t\) on \(L^2[0,1]\), with \(e=1\). Polynomials are dense and \(T=T^*\) has no eigenvalues, so the weights above give limiting maximum zero. Yet for \(x=\sqrt2\,\mathbf1_{[0,1/2]}\), one has **\(d_n(x)^2=1/2\) for every \(n\ge1\)**: \(x/\sqrt2\) belongs to the orbit span already at \(n=1\), and \(e-x/\sqrt2\) is orthogonal to every iterate. Slower weights placing this same \(x\) in a compact \(K_C\) therefore give a positive limiting maximum.

What remains missing is a way to choose weights for an *arbitrary* candidate \(T\) that retain a positive gap without already knowing a noncyclic vector. Compactness preserves such a gap but does not supply it.
