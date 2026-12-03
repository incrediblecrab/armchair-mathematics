REPORT:

Neither `answer_P` nor `answer_notP` is proved. I obtained an explicit cyclic contraction for which **two divisor choices of exactly the same rank, along the same compressions, give different endpoint tests**. For one choice the weak limit has spectrum \([0,1]\) but neither endpoint is an atom. For the other, both endpoint masses at the first Krylov coordinate are at least \(32/[9(\pi^2+8)]\). The operator and its adjoint have no eigenvalues, and no nonzero polynomial in the operator is compact.

**Construction.** On \(\ell^2(\mathbb N_{\ge1})\), let \(Ae_j=e_{j-1}+e_{j+1}\), with \(e_0=0\). Set
\[
s(t)=\tfrac12\log(t)\sin(\log t),\qquad d_j=e^{s(j)},\qquad De_j=d_je_j,
\]
and define \(T=DAD^{-1}/4\) initially on finite sequences. Since \(|s'(t)|\le(1+\log t)/(2t)\le1/2\), adjacent weight ratios in either direction are at most \(\sqrt e\). Thus \(T\) extends to a contraction of norm at most \(\sqrt e/2\). Its forward entries are nonzero, so its \(n\)-th Krylov space from \(e_1\) is exactly the first \(n\) coordinates. Its compression has distinct eigenvalues and eigenvectors \(D_n(\sin(j\theta_r))_{j=1}^n\), where \(\theta_r=r\pi/(n+1)\), \(1\le r\le n\). In particular, every selection below is a divisor subspace.

Take \(n\) to be the nearest even integer to \(e^{2\pi l}\), with \(l\to\infty\). Then \(d_{n+c}\to1\) for each fixed integer \(c\).

**Cut with no endpoint atoms.** Select the odd frequencies \(r\), and let \(Q_n\) be the orthogonal projection onto their span. Before multiplication by \(D_n\), these frequencies span the reversal-symmetric vectors, since \(\sin((n+1-j)\theta_r)=(-1)^{r+1}\sin(j\theta_r)\). After multiplication, the subspace is the orthogonal sum of the lines through
\[
d_je_j+d_{n+1-j}e_{n+1-j},\qquad 1\le j\le n/2.
\]
Thus for \(n>2m\), the first \(m\) corner of \(Q_n\) is diagonal, with entries \(d_j^2/(d_j^2+d_{n+1-j}^2)\). The weak limit is diagonal with entries \(q_j=d_j^2/(1+d_j^2)\). Its spectrum is all of \([0,1]\): \(s\) crosses every real level arbitrarily far out, and \(s'(t)\to0\), so integer samples approximate every level. Nevertheless, for \(m\ge j\) the two corner moments converge in \(n\) to exactly \(q_j^k\) and \((1-q_j)^k\). Both vanish as \(k\to\infty\) for every \(j\).

**Cut with both endpoint atoms.** Instead select \(1\le r\le n/2\), still of rank \(n/2\). Write \(Q_n\) for this new projection. Let \(g(\theta)=\max(\sin(2\theta),0)\) on \([0,\pi]\), and set
\[
u_{n,j}=\frac{2}{n+1}\sum_{r=1}^n g(\theta_r)\sin(j\theta_r),\qquad 1\le j\le n.
\]
Define \(v_n\) likewise with \(g(\pi-\theta)\). The sampled functions have disjoint frequency supports in the selected and unselected halves. Consequently \(x_n=D_nu_n\) belongs to the range of \(Q_n\), and \(y_n=D_n^{-1}v_n\) belongs to its orthogonal complement.

Both witnesses converge **in norm**, despite the unbounded diagonal weights. Indeed, the continuous sine coefficients \(u_j=(2/\pi)\int_0^\pi g(\theta)\sin(j\theta)\,d\theta\) are
\[
u_2=\tfrac12,\qquad u_j=0\ \text{for other even }j,\qquad
u_j=\frac{4\sin(j\pi/2)}{\pi(4-j^2)}\ \text{for odd }j.
\]
The reflected coefficients are \(v_j=(-1)^{j+1}u_j\). By absolute convergence and discrete sine orthogonality, the error \(u_{n,j}-u_j\) consists of the signed aliases at \(2a(n+1)\pm j\), \(a\ge1\). Their total is \(O(n^{-2})\) uniformly for \(j\le n\), and likewise for \(v\). Since \(d_j^2,d_j^{-2}\le j\), the squared weighted error through coordinate \(n\) is \(O(n^{-4}\sum_{j\le n}j)=O(n^{-2})\); the squared tail is \(O(\sum_{j>n}j^{-3})=O(n^{-2})\). Thus \(x_n\to x=Du\) and \(y_n\to y=D^{-1}v\).

Every weak operator cluster point \(Q\) therefore satisfies \(Qx=x\) and \(Qy=0\). Both witnesses have first coordinate \(4/(3\pi)\), and both squared norms are at most
\[
\sum_{j\ge1}j|u_j|^2=\tfrac12+\frac4{\pi^2},
\]
using \(j/(j^2-4)^2=((j-2)^{-2}-(j+2)^{-2})/8\) to telescope the odd terms. Hence **each endpoint spectral projection has squared mass on \(e_1\) at least \(32/[9(\pi^2+8)]\)**. These are bounds on the requested ordered limits: along a weakly convergent subsequence each fixed corner converges in norm; then \(P_m QP_m\to Q\) strongly, also for fixed powers; finally \(Q^k\) and \((I-Q)^k\) converge strongly to the two endpoint projections. In particular \(\ker(I-Q)\) is nonzero and proper, and is \(T\)-invariant by \(T^*(I-Q)T\le I-Q\).

To check the exclusions, an eigenvector of \(T\) or \(T^*\) would have coordinates \(d_jw_j\) or \(d_j^{-1}w_j\), respectively, with \(w_0=0\) and \(w_{j+1}=4\lambda w_j-w_{j-1}\). A nonzero such solution grows exponentially off \([-1/2,1/2]\), grows linearly at its endpoints, and in its interior is a nonzero multiple of \(\sin(j\theta)\). None gives a square-summable vector: \(d_n,d_{n+1}\to1\) on the chosen subsequence, and \(\sin^2(n\theta)+\sin^2((n+1)\theta)\ge1-|\cos\theta|>0\) in the interior. Also, for a polynomial of degree \(h\) with leading coefficient \(a_h\ne0\), the \(e_{j+h}\) coordinate of \(p(T)e_j\) tends to \(a_h4^{-h}\), since \(d_{j+h}/d_j\to1\). This rules out compactness.

The positive calculation works for any such bounded diagonal distortion with \(d_j^{\pm2}\le j\): the decisive estimate is the uniform tail of the two frequency-localized witnesses, not the rank fraction or the limiting spectral extremes. I did not establish a divisor choice giving comparable tail control for a general Krylov compression.
