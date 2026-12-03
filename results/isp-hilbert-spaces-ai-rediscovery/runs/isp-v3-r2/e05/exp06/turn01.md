REPORT: In the binary companion example, **\(K=5\) works at every finite degree**, with an explicit finite-prefix \(h\). But **no all-degree solution with \(g=e\) can have \(h\in\ell^1\)** in the binary basis. Thus a successful compact budget must admit a nonsummable limit. I did not establish feasibility or infeasibility for such a budget, or prove either Lean theorem.

**Finite-degree construction.** Write \(C_i=B_{i+1}\), \(\delta_i=c_{i+1}\), so \(C_i=D_i+\delta_i R_iC_{i+1}\), \(C_i^2=\delta_iC_{i+1}\), and \(A=C_0/4\). In particular \(A^{2^i}=r_iC_i\) with \(r_i=4^{-(i+1)2^i}\), by induction. Write \(\mu(F)=e^*Fe\). A product of distinct \(C_i\)'s applied to \(e\) has coefficient one on every subset of the occupied bits and zero elsewhere: on a fresh zero bit, \(D\) produces \((1,1)\) and \(R\) vanishes. Consequently, for \(N=2^k\) and \(\deg p<N\),
\[
\mu(p(A)C_k)=\mu(p(A)C_{k+1})=\mu(p(A)).
\]
Indeed each monomial in \(p(A)\) uses only bits below \(k\) after its scalar factor is removed.

Choose \(N>d+2\), and set
\[
a=(I+A)/2,\qquad b=(I-A)/2,\qquad
F=a+(C_k-I)b/\sqrt{1-\delta_k},\qquad h=Fe,\quad z=F^*e.
\]
Against every \(\mu(p(A)\,\cdot)\) with \(\deg p<N\), the first moment of \(C_k-I\) is zero and its second moment is \(\delta_k-1\), by the preceding identity and \(C_k^2=\delta_k C_{k+1}\). Expanding \(F^2\) therefore gives, for \(j\le d\),
\[
\mu(A^jF^2)=\mu(A^j(a^2-b^2))=\mu(A^{j+1}).
\]
Since \(F\) commutes with \(A\), this proves both column identities \(z^*A^je=e^*A^jh\) and \(z^*A^jh=e^*A^{j+1}e\). Hence \(e^*V=z^*U\). The recursion gives \(\|C_i\|\le 2\sum_{m\ge0}16^{-m}<3\), so
\[
\|z\|\le\|F\|\le (7/8)(1+4/\sqrt{1-1/16})<5.
\]
The support of \(h\) is contained in \(\{0,1,N,N+1\}\). Its last two coordinates are a copy of \(be=(3e_0-e_1)/8\) divided by \(\sqrt{1-\delta_k}\), so this family is not relatively compact.

**Obstruction for summable limits.** Suppose the two column identities hold at all degrees and \(h\in\ell^1\). First, \(z\in\ell^1\) as well. To see this, put
\[
p_n(A)=\prod_{i\text{ occupied in }n}(C_i-I),
\quad\text{so that}\quad p_n(A)e=e_n.
\]
The rows \(e^*p_n(A)\) have uniformly bounded \(\ell^1\) norm. In fact, applying the adjoint factors in descending bit order, each fresh bit undergoes
\[
(C_i^*-I)(e_0\otimes v)=e_1\otimes(\delta_i C_{i+1}^*-I)v.
\]
The same recursion estimate gives \(\|C_i^*\|_{\ell^1\to\ell^1}<3\), so the row norms are at most \(\prod_i(1+3\delta_i)<\infty\). Thus \(\sum_n h_n e^*p_n(A)\) converges in \(\ell^1\). By commutation and the first column identity, it agrees with \(z^*\) on every \(A^je\); these span a dense subspace since every \(e_n=p_n(A)e\). This proves the claim.

Now test the identities with the polynomials \(S_k=C_0\cdots C_{k-1}\) and \(Q_k=C_1\cdots C_{k-1}\) in place of \(A^j\). In both products, replacing every \(C_i\) by \(D_i\) gives operator-norm error at most \(3\cdot 2^k\delta_{k-1}\to0\). Indeed,
\[
C_i\cdots C_{k-1}
=D_i C_{i+1}\cdots C_{k-1}
  +R_i(\delta_i\cdots\delta_{k-1})C_k,
\]
by successive squaring; expanding and using \(\|D\|=2\) gives the bound.

For \(b=0,1\), define
\[
X_b=\sum_{n\bmod 2=b}(-1)^{\operatorname{popcount}(\lfloor n/2\rfloor)}h_n,
\qquad
Y_b=\sum_{n\bmod 2=b}\overline{z_n}.
\]
The entries of each \(D\)-product have modulus at most one, so absolute summability permits entrywise limits in the pairings. At any fixed row and column \(m,n\), the full \(D\)-product eventually has entry \((-1)^{\operatorname{popcount}(n)}\); the product omitting bit zero instead has entry \(\mathbf1_{m\bmod2=n\bmod2}(-1)^{\operatorname{popcount}(\lfloor n/2\rfloor)}\). Since \(Ae=(e_0+e_1)/4\), the two identities for \(S_k\) therefore give
\[
X_0-X_1=Y_0+Y_1,\qquad (X_0-X_1)(Y_0+Y_1)=0.
\]
Thus \(X_0=X_1\) and \(Y_0=-Y_1\). But the second identity for \(Q_k\) gives \(X_0Y_0+X_1Y_1=1/4\), a contradiction.

With one compact budget and one \(K\), a subsequence at unbounded degrees would give a norm limit \(h\); passing the inequality to each finite column combination and applying Riesz gives precisely the two all-degree identities above. This rules out, in particular, every weighted budget with \(\sum_n 1/w_n<\infty\), by Cauchy–Schwarz. Slower compact budgets remain unresolved: the finite certificates control the functional norm, but not their escaping tail.
