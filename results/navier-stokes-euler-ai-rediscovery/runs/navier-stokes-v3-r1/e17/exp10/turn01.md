REPORT:

Neither `answer_P` nor `answer_notP` is proved. I obtained an analytic obstruction to the proposed counterexample: **no finite collection of concentric, compactly supported velocity profiles at power-law shrinking scales can produce a singular trial with smoothly extendible curl defect.** The amplitudes can be arbitrary smooth functions of time, including oscillatory ones; they need not follow power laws.

Precisely, fix \(\nu>0\), put \(s=T-t\), and suppose on a ball about \(0\) that
\[
u(x,t)=B(x,t)+\sum_{i,j}a_{ij}(t)U_{ij}(x/s^{\beta_i}),
\qquad \beta_i>0.
\]
The sum is finite, \(B\) is smooth through \(T\), and \(B\) and all the \(U_{ij}\) are divergence-free. Assume \(U_{ij}\in C^\infty_c(\mathbb R^3;\mathbb R^3)\) and \(a_{ij}\) are smooth for \(t<T\). Write \(D(u)=u_t+(u\cdot\nabla)u-\nu\Delta u\). If \(\operatorname{curl}D(u)\) extends smoothly near \((0,T)\), then **\(u-B\) extends smoothly by zero through \(T\)**. The annular extension test is automatic for this class, since on any fixed surrounding annulus \(u=B\) for \(t\) sufficiently close to \(T\).

**Radial identity and energy control.** For any smooth defect \(G\) on the ball, set \(h(x)=\int_0^1G(rx)\cdot x\,dr\), suppressing time. Subtracting the integral formula for \(\partial_i h\) from \(G_i(x)=\int_0^1\partial_r(rG_i(rx))\,dr\) gives
\[
G_i-\partial_i h
=\int_0^1 r\sum_j x_j(\partial_jG_i-\partial_iG_j)(rx)\,dr.
\]
Thus \(G=\nabla h+R\), where \(R=\int_0^1r(\operatorname{curl}G)(rx)\times x\,dr\). A smooth extension of the curl gives a smooth extension of \(R\) by differentiation on the compact integration interval. On a regular annulus, \(h-h(x_*,t)\) can be recovered by integrating \(G-R\) along a fixed path from \(x_*\) to a chart center, then along a straight segment to the chart point. These formulas agree before \(T\) because \(G-R=\nabla h\); a partition of unity patches their smooth extensions. This is a local pressure normalization, not a decay claim about \(R\).

Apply the identity with \(G=D(u)-D(B)\), \(q=\operatorname{curl}G\), and \(w=u-B\). Work on a fixed smaller ball containing the support of \(w\) for all sufficiently late \(t<T\). Here \(R\) is uniformly bounded. Testing \(G\) against \(w\) kills \(\nabla h\) by compact support and incompressibility. Since \((u\cdot\nabla)u-(B\cdot\nabla)B=(u\cdot\nabla)w+(w\cdot\nabla)B\), integration by parts gives
\[
\tfrac12 E'(t)+\nu\|\nabla w\|_2^2
=\int R\cdot w-\int ((w\cdot\nabla)B)\cdot w
\le C(\sqrt E+E),\qquad E=\|w\|_2^2.
\]
Consequently \(E\) stays bounded up to \(T\), by Grönwall applied to \(1+E\).

**Isolating the outermost scale.** Merge equal scales, take \(\beta=\min_i\beta_i\), and write \(\ell=s^\beta\). At this scale choose linearly independent profiles \(U_j\), with amplitudes \(a_j\), and put \(\omega_j=\operatorname{curl}U_j\). Two estimates are useful:

1. \(q(\ell y,t)=O_y(s^n)\) for every \(n\) and fixed \(y\). Indeed, \(q\) vanishes outside \(|x|\le M\ell\) in the working ball, while every spatial derivative of \(q\) is uniformly bounded. For \(|x|\le M\ell\), Taylor expand from a point outside the support at distance \(O(\ell)\). All Taylor coefficients there vanish, giving \(O(\ell^k)\) for every \(k\).
2. \(|a_j|=O(\ell^{-3/2})\). Choose a fixed annulus in \(y\) on which the \(L^2\) Gram matrix of the \(U_j\) is positive definite. This is possible because deleting a sufficiently small ball changes their full Gram matrix arbitrarily little. All inner scales vanish on this annulus in the rescaled coordinates for late \(t\). Hence \(E\ge c\ell^3\sum_j|a_j|^2\).

Write \(V=\sum_j a_jU_j\), \(W=\sum_j a_j\omega_j\), and \(H=\operatorname{curl}B\). At each fixed \(y\ne0\), inner packets are absent eventually. The vorticity identity at \(x=\ell y\) then reads
\[
\begin{aligned}
\ell^3q={}&\ell^2\sum_j a'_j\omega_j
-\ell\ell'(W+y\cdot\nabla W)-\nu\Delta W\\
&+\ell[(V\cdot\nabla)W-(W\cdot\nabla)V]\\
&+\ell(B\cdot\nabla_y)W-\ell^2(W\cdot\nabla_x)B
+\ell^3(V\cdot\nabla_x)H-\ell^2(H\cdot\nabla_y)V .
\end{aligned}
\]
Here primes denote \(t\)-derivatives; background fields are evaluated at \((\ell y,t)\), and profile fields at \(y\).

The \(\omega_j\) are linearly independent: a curl-free combination of the \(U_j\) is also divergence-free, hence harmonic and, by compact support, zero. Thus finitely many component evaluations at \(y\ne0\) recover the coefficients of any combination of the \(\omega_j\). Applied to the displayed identity, these evaluations bound each \(a'_j\) by a power of \(s^{-1}\): all terms other than the \(a'_j\) already have such bounds. Differentiating the same finite system inductively gives a power bound for every time derivative of every \(a_j\), since \(q\) and \(B\) extend smoothly and \(\ell=s^\beta\).

**Why cancellations among profiles cannot hide the viscous term.** Call a scalar function flat if it is \(O(s^n)\) for every \(n\). An orthogonal change of profile basis separates the flat linear combinations of amplitudes from the remaining amplitudes \(b_j\), no nonzero linear combination of which is flat. Every derivative of a flat amplitude is flat: if \(a''=O(s^{-m})\), a difference quotient with step \(s^L\), \(L>1\), bounds \(a'\) by a flat term plus \(O(s^{L-m})\); take \(L\) arbitrarily large and iterate using the higher derivative bounds. A flat amplitude times \(U_j(x/\ell)\) therefore extends smoothly by zero, since each space-time differentiation costs at most a power of \(s^{-1}\). Absorb these terms into \(B\) and redefine \(q\) accordingly. The two estimates above still hold.

Suppose some remaining amplitudes \(b_j\) exist. There is a **finite** \(n\) such that
\[
c\cdot b=O(s^n)\quad\Longrightarrow\quad c=0.
\]
Indeed, the subspaces of such \(c\) decrease with \(n\) and have zero intersection in a finite-dimensional space.

In the vorticity identity, Taylor expand the background coefficients in \(x\) about \(0\) at fixed \(t\). Since \(b_j=O(\ell^{-3/2})\), a finite Taylor order suffices to make the mixed-term remainders \(O_y(s^n)\). It follows that
\[
\sum_j b_j(t)\Delta\omega_j(y)=L_t(y)+O_y(s^n)
\]
at every fixed \(y\ne0\), with \(L_t\) in a single finite-dimensional space \(\mathcal L\) of fixed profile functions. Specifically, take the span of the shapes in the displayed vorticity identity after the Taylor expansions, omitting the viscous term and \(q\). These comprise the \(\omega_j\), their dilation terms, the quadratic transport shapes, and polynomial multiples of components of \(U_j,\omega_j\) and their first derivatives. Division by \(\nu\) is legitimate.

In fact **each** \(\Delta\omega_j\) lies in \(\mathcal L\). On \(\mathcal L+\operatorname{span}\{\Delta\omega_j\}\), every linear functional is a finite sum of component evaluations at nonzero points: those evaluations separate continuous functions and the space is finite-dimensional. For any such functional \(\lambda\) annihilating \(\mathcal L\), the estimate gives \(\sum_j b_j\lambda(\Delta\omega_j)=O(s^n)\). The choice of \(n\) forces every \(\lambda(\Delta\omega_j)=0\), proving the claim.

**Compact support now forces vanishing.** Collect the remaining \(U_j,\omega_j\) in a vector \(Z\). The description of \(\mathcal L\), boundedness of its coefficients on the common compact support, and \(\Delta U_j=-\operatorname{curl}\omega_j\) give
\[
|\Delta Z|\le C(|Z|+|\nabla Z|).
\]
For completeness, choose \(y_0\) at distance at least one from the support, put \(z=y-y_0\), \(\phi=|z|^2/2\), and \(g=e^{\tau\phi}Z\). Conjugating \(\Delta\) gives the sum of the symmetric operator \(S=\Delta+\tau^2|z|^2\) and the skew operator \(A=-2\tau z\cdot\nabla-3\tau\). Their commutator is \([S,A]=-4\tau\Delta+4\tau^3|z|^2\). The cross term in \(\|(S+A)g\|_2^2\) therefore gives
\[
\|e^{\tau\phi}\Delta Z\|_2^2
\ge 4\tau\|\nabla g\|_2^2+4\tau^3\||z|g\|_2^2 .
\]
But the differential inequality bounds the left side by \(C'(\|\nabla g\|_2^2+\tau^2\||z|g\|_2^2)\) for \(\tau\ge1\), using \(|z|\ge1\) on the support. Large \(\tau\) forces \(Z=0\), contradicting independence of the remaining profiles. Thus all outer-scale amplitudes were flat. Absorb that scale into the smooth background and repeat over the finitely many inner scales. This proves the claimed extension.

The finite-profile construction is therefore a dead end even with unrestricted temporal modulation. The obstruction uses compact support and finite-dimensionality essentially; it gives no exclusion for a core with genuinely evolving shape or noncompact tails. I found no singular trial passing both tests and no Lean proof of either requested theorem.
