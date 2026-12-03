REPORT: Neither `answer_P` nor `answer_notP` is proved. The conditioning obstruction is real, but it does not yield a contradiction: I constructed a cyclic contraction for which the dyadic Krylov sections are diagonalizable and, for \(N=2^k\),
\[
h_{N,d}=(4N)^{-d}\quad(1\le d<N),\qquad
\kappa_N\ge \frac{4^{N-1}}{N}.
\]
Neither the operator nor its adjoint has an eigenvalue, and no nonzero polynomial in the operator is compact. These are mathematical results, not Lean proofs.

**General bound.** For a cyclic unit vector \(e\), let \(E_k=\operatorname{span}\{e,\ldots,T^{k-1}e\}\) and \(b_k=\operatorname{dist}(T^ke,E_k)\). Every \(b_k>0\), since otherwise \(E_k\) would be finite-dimensional, invariant, and contain \(e\). For monic \(q\) of degree \(d\) and \(dm<n\), the vector \(q(T_n)^m e=q(T)^m e\) differs from \(T^{dm}e\) by an element of \(E_{dm}\). Diagonalizing \(T_n\) and taking the infimum over \(q\) therefore gives
\[
b_{dm}\le \kappa_n h_{n,d}^{\,m}.
\]
In particular, along any diagonalizable subsequence with \(h_{n,d}\to0\), one has \(\kappa_n h_{n,d}^{\,L}\to\infty\) for every fixed \(L\ge0\): choose an integer \(m>L\) and use the lower bound \(b_{dm}h_{n,d}^{L-m}\).

**Exact construction.** Work on \(\ell^2(\mathbb N_0)\) with basis \(e_i\). A subscript \(j\) on a two-by-two matrix means it acts on bit \(j\) of the binary index \(i\), with the other bits fixed. Matrices on different bits commute. Set
\[
D=\begin{pmatrix}1&-1\\1&-1\end{pmatrix},\qquad
R=\begin{pmatrix}0&1\\0&0\end{pmatrix},\qquad
a_j=2^{-(j+2)2^j},\qquad c_j=a_{j+1}/a_j^2=2^{-2^{j+1}}.
\]
Define
\[
B_j=\sum_{\ell\ge j}\left(\prod_{s=j}^{\ell-1}c_sR_s\right)D_\ell,\qquad T=a_0B_0 .
\]
The series converge in norm with \(\|B_j\|\le 2\sum_{t\ge0}4^{-t}=8/3\), so \(\|T\|\le2/3\). Since \(D^2=R^2=0\) and \(DR+RD=I\), squaring \(B_j=D_j+c_jR_jB_{j+1}\) gives \(B_j^2=c_jB_{j+1}\). Hence \(T^{2^j}=a_jB_j\).

If bit \(j\) of \(i\) is zero, then \(B_je_i=e_i+e_{i+2^j}\). Consequently, writing \(J(i)\) for the set of occupied bits,
\[
p_i(z)=\prod_{j\in J(i)}(z^{2^j}-a_j)
\quad\Longrightarrow\quad
p_i(T)e_0=\left(\prod_{j\in J(i)}a_j\right)e_i .
\]
Indeed, each factor sets one previously unoccupied bit. Since \(p_i\) is monic of degree \(i\), this proves \(E_n=\operatorname{span}\{e_0,\ldots,e_{n-1}\}\) and gives the exact Krylov residual \(b_i=\prod_{j\in J(i)}a_j\).

The compression \(T_n\) has characteristic polynomial \(p_n\): the first \(n\) Krylov vectors agree with those of \(T\) and are independent, while \(p_n(T_n)e_0=P_{E_n}p_n(T)e_0=0\). For \(N=2^k\), its roots are thus the distinct points \(r\omega^\ell\), where \(r=a_k^{1/N}=1/(4N)\) and \(\omega=\exp(2\pi i/N)\). For every monic \(q\) of degree \(d<N\),
\[
\frac1N\sum_{\ell=0}^{N-1}\omega^{-\ell d}q(r\omega^\ell)=r^d .
\]
This gives the minimax lower bound \(r^d\), attained by \(q(z)=z^d\). Finally \(b_{N-1}=\prod_{j<k}a_j=N^{-N}\), so using \(d=1,m=N-1\) gives the claimed exponential conditioning bound.

**Why the usual exclusions do not remove the example.** The bound \(\|T^{2^j}\|\le(8/3)a_j\) rules out nonzero eigenvalues for both \(T\) and \(T^*\). Also \(B_j\to I\) in the weak operator topology: on each fixed \(e_i\), eventually \(B_je_i=e_i+e_{i+2^j}\), and the \(B_j\) are uniformly bounded. Since \(B_j=T^{2^j}/a_j\), this rules out kernel vectors for both operators. Finally, \(T\) is a norm limit of operators acting on finitely many bits. Every such operator has distance from the compacts equal to its norm, because it acts identically on infinitely many orthogonal copies of its finite bit space. This equality passes to the norm closure, hence to every \(p(T)\); and \(p(T)\ne0\) for \(p\ne0\) by Krylov independence.

Thus even exponential loss of conditioning on collapsing sections is compatible with the eigenvalue-free, non-polynomially-compact reduction. The missing step is an implication from that loss to a **fixed nonzero vector with nondense polynomial orbit**. The estimates concern changing finite sections and do not supply such a vector, nor do they show every vector is cyclic.
