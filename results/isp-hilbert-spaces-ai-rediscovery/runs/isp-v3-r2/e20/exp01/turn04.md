REPORT:

**The least normalized reconstruction norm diverges for the stated boundary series.** In particular, \(\ker A^*=\{0\}\) and \(A\) has dense range. This is an analytic result about the ternary candidate, not a Lean proof of `answer_P` or `answer_notP`. It rules out obtaining a proper invariant subspace as \(\overline{\operatorname{ran} A}\).

Write
\[
\gamma=\frac{2\log 2}{3\log 3},\qquad \alpha=1+\gamma=1/p,\qquad
X_j=W_j/a_j,\qquad \epsilon_j=a_{j+1}/a_j=2^{-2\cdot3^j},
\]
where \(X_j\) acts identically on the digits below \(j\). The block formula gives \(X_j^3=-\epsilon_j X_{j+1}\), \(\|X_j\|=1\), and hence \(W^{3^j}/r_j=(-1)^jX_j\). Thus
\[
A=X_0+D,\qquad D=\sum_{j\ge1} b_j X_j,\qquad b_j=(-1)^j(j+1)^{-\alpha}.
\]
All these operators commute, and the series converges in operator norm.

**Second-digit elimination.** For \(A^*y=0\), the first digit gives \(y_1=-D^*y_0,\ y_2=-(D^*)^2y_0\) and \(((D^*)^3-\epsilon_0 X_1^*)y_0=0\). At the next digit put \(t=\epsilon_1 X_2^*\), \(f=\sum_{j\ge2}b_j X_j^*\), \(b=b_1\), \(k=\epsilon_0\). Then \(D^*=f+bU\), where
\[
U=\begin{pmatrix}0&I&0\\0&0&-I\\t&0&0\end{pmatrix}.
\]
The reduced operator is \(R=C_0+C_1U+C_2U^2\), with
\[
C_0=f^3-b^3t,\quad C_1=3bf^2-k,\quad C_2=3b^2f.
\]
In particular the mixed powers do not disappear. Writing \(y_0=(v_0,v_1,v_2)\) and \(\Delta=C_1^2-C_0C_2\), its first two rows imply
\[
\Delta v_1=-(C_0C_1+tC_2^2)v_0,\qquad
\Delta v_2=-(C_0^2+tC_1C_2)v_0 .
\]
The remaining scalar equation is
\((C_0^3-tC_1^3+t^2C_2^3+3tC_0C_1C_2)v_0=0\). These division-free identities were checked symbolically. The determinant alone gives no reconstruction-norm estimate. Instead, the following bound controls **all** mixed powers of \(D\) on a dense space of test vectors.

**Tail-power bound.** There is a dense set of \(x\) such that, as \(R\to\infty\),
\[
\sup_{|z|=R}\|\exp(zD)x\|\ \le\ \|x\|\exp\big(o(R^{1/\alpha})\big). \tag{1}
\]
The important point is the little-\(o\), not just an order bound. Here is the construction.

Identify the digit space with the infinite Hilbert tensor product of copies of \(\mathbb C^3\) with reference vector \(\xi=(1,1,1)/\sqrt3\). Let \(N e_0=e_1,\ N e_1=-e_2,\ N e_2=0\), and let \(N_j\) act on digit \(j\). The only block of \(X_j\) omitted by \(N_j\) is the wrap, so \(\|X_j-N_j\|\le\epsilon_j\).

Partition the digits \(j\ge1\) into successive blocks \(B_l\) of lengths \(L=l^4\). On each block define
\[
E=\sqrt2\sum_{j\in B_l}(-1)^jN_j,\quad F=E^*,\quad H=[E,F],
\qquad C=H^2/4+(EF+FE)/2.
\]
On a single digit the commutator is \(\operatorname{diag}(-2,0,2)\), so \([H,E]=2E\) also on the block. Consequently \([C,E]=0\): the commutators of the two summands of \(C\) with \(E\) are respectively \((HE+EH)/2\) and its negative. Also \(C\ge FE/2\). In the reference state, the single-digit expectations of \(E,F,H\) are all zero, and the single-digit \(C\) is \(2I\). By product factorization the cross terms have zero expectation, giving
\[
\langle \xi^{\otimes L},C\xi^{\otimes L}\rangle=2L.
\]
Let \(P_l\) be the spectral projection of \(C\) on \([0,L^{3/2}]\). It follows that
\[
\|(I-P_l)\xi^{\otimes L}\|^2\le 2L^{-1/2},\qquad
\left\|\left.\sum_{j\in B_l}(-1)^jN_j\right|_{\operatorname{ran}P_l}\right\|\le L^{3/4}.
\]
The restriction in the second inequality is to an invariant space, by \([C,E]=0\).

Take as test vectors the union over \(l_0\) of the spaces on which \(P_lx=x\) for every \(l\ge l_0\). This union is dense: on any cylinder vector, projecting all blocks beyond its support from \(l_0\) onward loses at most \(2\sum_{l\ge l_0}l^{-2}\) times its squared norm. This follows first for finite products of the commuting projections and then for their strong limit.

To prove (1), first bound the cost of the low digits **without** deleting their carries. For \(j\ge1\), iteration of the cube identity gives
\[
\|X_j^{3^h}\|=2^{-2h3^{j+h-1}}\le 2^{-2h3^h}.
\]
For \(n=\sum_h u_h3^h\) in base three, \(\sum_h h u_h3^h\ge n\log_3n-O(n)\): if \(q=\lfloor\log_3n\rfloor\), the deficit from \(qn\) is at most \(2\cdot3^q\sum_{i\ge0}i3^{-i}\). Hence \(\|X_j^n\|\le (C_1 n^{-3\gamma})^n\) uniformly for \(j\ge1\). Summing the exponential series gives
\[
\|\exp(z b_j X_j)\|\le \exp(C_2 R^{1/(1+3\gamma)}).
\]
Indeed the series is bounded by \(\sum_n(C_1R)^n/(n!)^{1+3\gamma}\), which is at most \(\exp((1+3\gamma)(C_1R)^{1/(1+3\gamma)})\).

Choose \(J\) to be the first block start at least \(\log_3((R+2)^2)\). Since block lengths are little-\(o\) of their starting indices, \(J=O(\log R)\). Commutativity lets us factor out all \(j<J\) at total cost \(\exp(o(R^{1/\alpha}))\), since \(1+3\gamma>\alpha\). For \(j\ge J\), replacing \(X_j\) by \(N_j\) in the tail exponential costs, in operator norm, at most
\[
R e^{C_3R}\sum_{j\ge J}|b_j|\epsilon_j
\le C_3R e^{C_3R}2^{-2\cdot3^J}=o(1),
\]
by the exponential difference bound, with \(C_3\ge\sum|b_j|\).

It remains to estimate the exponential of the independent-digit sum. Put \(T=R^{1/\alpha}\), and fix \(0<\delta<1/2\). Split the blocks starting at \(s\ge J\) into three ranges.

1. For \(s<\delta T\), all the digits involved are at most \(2\delta T\) for large \(R\). Since \(N_j^3=0\), each exponential has norm at most \((1+R|b_j|)^2\). The total log cost divided by \(T\) is at most \(2\int_0^{2\delta}\log(1+u^{-\alpha})\,du\), by the decreasing-function sum bound.
2. For \(\delta T\le s\le T/\delta\), put \(c_s=(s+1)^{-\alpha}\). The block generator is \(c_s\sum_{j\in B_l}(-1)^jN_j\) plus a commuting error of norm \(o(c_s L)\), uniformly as \(s\to\infty\), because \(L/s\to0\). On a test vector the equal-coefficient part costs at most \(\exp(Rc_sL^{3/4})\). The error exponential can be applied afterward, so it need not preserve \(\operatorname{ran}P_l\). Here \(Rc_s\le\delta^{-\alpha}\), and the sum of the block lengths is \(O_\delta(T)\); thus the total log cost is \(o_\delta(T)\). The block bounds multiply because different blocks act on different tensor factors and the vector is fixed by all their projections.
3. For \(s>T/\delta\), the total log cost is at most \(R\sum_{j>T/\delta}(j+1)^{-\alpha}=O(\delta^{\alpha-1}T)\).

The first and third normalized bounds tend to zero with \(\delta\). This proves (1).

**Why this forces divergence.** Cauchy's coefficient bound in (1), at \(R=n^\alpha\), gives for every test vector
\[
\|D^n x\|\le \|x\|n!\,n^{-\alpha n}e^{o(n)}
\le \|x\| n^{-\gamma n}e^{o(n)} .
\]
Now take \(d=3^m,\ n=2d\). The exact cube identity gives
\[
d^{\gamma n}X_0^n=X_m^2 \ \rightharpoonup\ -I/3 .
\]
Indeed \(\|X_m^2-N_m^2\|\le2\epsilon_m\), and between any two fixed cylinder vectors the unused digit contributes exactly \(\langle\xi,N^2\xi\rangle=-1/3\). In contrast,
\(d^{\gamma n}\|D^n x\|\le\|x\|2^{-\gamma n}e^{o(n)}\to0\).

If \(A^*y=0\), commutation gives \((X_0^*)^n y=(-D^*)^n y\) for every \(n\). Pairing with \(d^{\gamma n}x\) and taking the two limits gives \(\langle y,x\rangle=0\) for every test vector. Their density gives \(y=0\).

Finally, if \(\mathcal C_m\) is the depth-\(m\) cylinder space, the least norm subject to \(y\perp A\mathcal C_m\) and \(\langle1,y\rangle=1\) is \(1/\operatorname{dist}(1,A\mathcal C_m)\), by orthogonal projection, with \(+\infty\) for infeasibility. The cylinder spaces increase to a dense union, and \(A\) is bounded with dense range, so these distances decrease to zero. Thus the finite-depth norm growth does not plateau. This closes the boundary-series kernel test; it does not establish that every nonzero vector is cyclic for \(W\), or decide \(P\).
