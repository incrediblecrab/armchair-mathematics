REPORT:

Neither `answer_P` nor `answer_notP` is proved. For the proposed line, I obtained the stronger paper bound
\[
I(f)\le e\,d\sqrt{km}+eB(4d^2+2d)\,k(k-1),
\]
for a degree-\(d\) PTF invariant under permutations within each of \(k\) blocks of size \(m\). Here \(B\) is the absolute Berry–Esseen constant. Thus \(m\ge d^2k^3\) suffices for the conjectured scale on this class, rather than \(m\ge d^4k^3\). The improvement comes from charging variation at a discriminant zero to its **multiplicity**, not charging \(d\) for every zero. This argument has not been formalized in Lean.

**Reduction to block sums.** Write \(Y_j=m^{-1/2}\sum_{i\in B_j}x_i\). Shift the representing polynomial upward by a sufficiently small positive constant so that all cube values are nonzero and no signs change. Averaging over within-block permutations now preserves every sign, since all terms averaged at a vertex have the same strict sign. The averaged polynomial is a linear combination of products of block elementary symmetric functions \(e_r\), with total index at most \(d\). Within one block, writing \(S=\sum x_i\), the identity
\[
S e_r=(r+1)e_{r+1}+(m-r+1)e_{r-1}
\]
follows by separating indices outside and inside the defining \(r\)-subset and using \(x_i^2=1\). With \(e_{-1}=0,\ e_0=1\), this makes \(e_r\) a polynomial of degree at most \(r\) in \(S\). Hence \(f=\operatorname{sgn}Q(Y)\) for a polynomial \(Q\) of total degree at most \(d\). Add an arbitrarily small \(\delta\sum_jY_j^d\), avoiding finitely many choices of \(\delta\), so that every pure degree-\(d\) coefficient is nonzero and all grid signs remain strict. In particular every coordinate slice has degree exactly \(d\), even at exceptional settings of the other coordinates.

**Charging a discrete edge.** Let \(\phi\) be the standard Gaussian density, and let \(W_j(z)\) be the sum of \(\phi(t)\) over the *distinct* real roots of the \(j\)-th slice with other coordinates \(z\). If \(r\) is the sum of the \(m-1\) signs left after deleting a bit, write \(b(r)=\Pr(r)\). For nonnegative admissible \(r\) below the maximum,
\[
\frac{b(r+2)}{b(r)}
=\frac{m-(r+1)}{m+(r+1)}
\le e^{-2(r+1)/m}.
\]
The central mass is at most \(m^{-1/2}\): for \(m-1=2a\) this is `blockCentral_bounds`, and for \(m-1=2a+1\) the central mass is \((2a+1)/(2a+2)\) times the central mass for \(2a\). Telescoping and using symmetry gives \(b(r)\le m^{-1/2}\exp(-(r^2-r_0^2)/(2m))\), where \(r_0\in\{0,1\}\) is the central nonnegative index. Consequently, throughout the edge interval \([(r-1)/\sqrt m,(r+1)/\sqrt m]\),
\[
b(r)\le e\sqrt{2\pi/m}\,\phi(t),
\]
since \((|r|+1)^2-r^2+r_0^2\le2m\). Each crossing contains a root in its interior, and the interiors for distinct admissible \(r\) are disjoint. Summing and multiplying by the \(m\) possible deleted bits gives
\[
I_j(f)\le e\sqrt{2\pi m}\;\mathbb E W_j(Y_{\ne j}). \tag{1}
\]

**Replacing one other block, including its atoms.** Freeze all but coordinates \(j,\ell\), writing \(t=Y_j,\ s=Y_\ell\) and \(q(s,t)\) for the resulting polynomial. Let \(u\) be the product of its distinct irreducible factors, normalized to be monic in \(t\). This is possible because the leading \(t\)-coefficient of \(q\) is a nonzero constant: each factor has constant leading coefficient, and there is no nonconstant factor in \(s\) alone. For *every* \(s\), the specialized \(q\) and \(u\) have identical root sets.

Put \(h=\deg_t u\). The polynomial \(D(s)=\operatorname{Res}_t(u,u_t)\) is nonzero by squarefreeness over \(\mathbb R(s)\), and \(\deg D\le(2h-1)d\) by the Sylvester determinant. At \(s=b\), put \(g_b=\deg\gcd(u(b,t),u_t(b,t))\). Then
\[
\sum_{b\in\mathbb R}g_b\le\deg D.
\]
Indeed, the specialized Sylvester matrix has nullity \(g_b\): after dividing both polynomials by their gcd, the kernel consists of multiples of the coprime syzygy, with multiplier of degree \(<g_b\). Constant row operations therefore give \(g_b\) rows vanishing at \(b\); extracting \(s-b\) from each shows \(\operatorname{ord}_bD\ge g_b\).

For \(R>0\), let \(N_R(s)\) count the distinct real roots in \([-R,R]\). It is constant on the complementary intervals of the zeros of \(D(s)u(s,R)u(s,-R)\), by continuity of roots of a monic polynomial. Neither endpoint polynomial is identically zero because \(q\) has a nonzero constant coefficient of \(s^d\). At an exceptional \(b\), compare \(N_R(b)\) with **each** one-sided limit using disjoint small disks around the roots at \(b\):

- Nonreal roots and real roots outside the interval contribute no change. A simple interior root stays real and interior.
- A root in the closed interval of multiplicity \(a\ge2\) contributes one at \(b\) and between zero and \(a\) nearby, a difference of at most \(a-1\) on each side.
- A simple endpoint root costs at most one on each side.

The repeated-root charges at \(b\) sum to at most \(g_b\) per side. The two endpoint polynomials have at most \(2d\) real zeros combined, counting the two endpoints separately. Thus, **including the actual point values**,
\[
\operatorname{Var}(N_R)\le2\deg D+4d\le4d^2+2d.
\]
For laws at Kolmogorov distance \(\eta\), the expectations of this step function differ by at most \(\eta\operatorname{Var}(N_R)\): its two increments at \(b\) multiply \(\mathbf1_{s\ge b}\) and \(\mathbf1_{s>b}\), and both tail discrepancies are bounded by \(\eta\). Now
\[
W_j=\int_0^\infty R\phi(R)N_R\,dR,\qquad
\int_0^\infty R\phi(R)\,dR=\phi(0).
\]
Berry–Esseen gives \(\eta\le B/\sqrt m\) for \(Y_\ell\) versus a standard Gaussian, since a fair sign has variance and third absolute moment both one. The one-block replacement error is therefore at most \(B\phi(0)(4d^2+2d)/\sqrt m\), uniformly in all frozen coordinates.

**Gaussian term.** For a standard Gaussian vector \(G\),
\[
\sum_j\mathbb E W_j(G_{\ne j})\le d\sqrt{k}/\sqrt{2\pi}. \tag{2}
\]
To see this without a smooth-hypersurface assumption, on each coordinate slice integrate \(\phi(t)|\partial_j Q|\mathbf1_{|Q|\le\epsilon}/(2\epsilon)\). As \(\epsilon\downarrow0\) the integral tends to \(W_j\): on each side of an isolated root the polynomial is locally monotone, and substitution by its value contributes \(\phi(t_{\rm root})/2\) in the limit, even at a multiple root. Away from the root neighborhoods there is no contribution for sufficiently small \(\epsilon\), since the slice is a nonconstant polynomial. Fatou and \(\sum_j|\partial_jQ|\le\sqrt{k}\|\nabla Q\|_2\) reduce (2) to bounding the corresponding Gaussian integral of \(\|\nabla Q\|_2\).

Take independent standard Gaussian vectors \(G,H\) and set \(T(\theta)=Q(G\cos\theta+H\sin\theta)\). For every realization,
\[
\frac1{2\epsilon}\int_0^{2\pi}\mathbf1_{|T|\le\epsilon}|T'|\,d\theta\le2d.
\]
A constant \(T\) contributes zero; otherwise substitution on its monotone arcs counts level preimages, at most \(2d\) per level on \([0,2\pi)\) since \(T\) is a trigonometric polynomial of degree at most \(d\). At each angle the Gaussian position and velocity are independent standard vectors, so conditional expected absolute speed in polynomial value is \(\sqrt{2/\pi}\|\nabla Q\|_2\). Taking expectations and dividing by \(2\pi\) gives
\[
\frac1{2\epsilon}\mathbb E[\mathbf1_{|Q(G)|\le\epsilon}\|\nabla Q(G)\|_2]
\le d/\sqrt{2\pi},
\]
as required.

Finally, telescope the \(k-1\) independent replacements for each \(j\) in (1), then apply (2). This gives the stated bound. The line works for the block-symmetric class; its obstruction for `Problem.P` is the block-sum reduction itself. An arbitrary PTF need not have that symmetry, and using singleton blocks leaves an additive term of order \(d^2n(n-1)\).
