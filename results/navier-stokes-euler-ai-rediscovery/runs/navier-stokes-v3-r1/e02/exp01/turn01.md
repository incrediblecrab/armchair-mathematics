REPORT:

**Neither `answer_P` nor `answer_notP` is established.** The Fourier restart argument gives an explicit necessary condition at a finite maximal time \(T\) of the smooth Fourier solution:
\[
\liminf_{t\uparrow T}\sqrt{\frac{T-t}{\nu}}\,W(v(t))
\ \ge\ \frac14\sqrt{\frac e2}.
\]
This is an analytic result, not a Lean-verified proof. The obstruction is that this rate is compatible with both bounded kinetic energy and finite time-integrated dissipation.

**Uniform force bound.** Normalize \(\widehat g(\xi)=(2\pi)^{-3}\int e^{-ix\cdot\xi}g(x)\,dx\), so products transform to convolutions without a constant, and put \(W(g)=\|\widehat g\|_1\). Take nonnegative decay constants \(C_0,C_4\) from `AdmissibleForce` at orders \(0,4\) and exponent \(6\). Each of the nine terms \(\partial_i^2\partial_j^2 f\) in \(\Delta^2 f\) is the fourth space-time derivative evaluated on four unit spatial vectors. This also holds at \(t=0\) by restriction to the spatial slice. Since
\[
\int_{\mathbb R^3}(1+t+|x|)^{-6}\,dx
=4\pi(1+t)^{-3}\int_0^\infty \frac{r^2}{(1+r)^6}\,dr
=\frac{2\pi}{15}(1+t)^{-3},
\]
the spatial \(L^1\) norms of \(f(t)\) and \(\Delta^2 f(t)\) are bounded by this expression times \(C_0\) and \(9C_4\), respectively.

Every slice is Schwartz by the spatial derivative decay assumptions. On \(|\xi|\le1\), bound \(|\widehat f|\) by \((2\pi)^{-3}\|f(t)\|_1\); on \(|\xi|>1\), use \(|\xi|^4\widehat f=\widehat{\Delta^2 f}\). The unit ball has volume \(4\pi/3\), and the exterior integral of \(|\xi|^{-4}\) is \(4\pi\). Thus
\[
 W(f(t))\le \frac{C_0/3+9C_4}{15\pi(1+t)^3}.
\]
The same argument with more derivatives gives integrable Fourier majorants with any polynomial weight for every time derivative of \(f\). Dominated convergence gives continuity in these weighted norms, including from the right at zero.

**Restart.** Write \(S_r(\xi)=e^{-\nu r|\xi|^2}\) and let \(\Pi(\xi)\) be orthogonal projection onto \(\xi^\perp\) for \(\xi\ne0\). Work in \(X=C([0,h];L^1_\xi)\) with the supremum norm. The linear part of the projected mild equation started at \(t\) is
\[
 G(r)=S_r\widehat v(t)+\int_0^r S_{r-s}\Pi\widehat f(t+s)\,ds,
 \qquad \|G\|_X\le A:=W(v(t))+hF,
\]
where \(F\) bounds \(W(f)\) on the interval. Let \(B(a,b)\) be the time integral of the negative projected heat divergence of the tensor convolution of \(a,b\). With the Frobenius tensor norm, \(|z\otimes w|=|z||w|\), and taking the divergence costs at most \(|\xi|\). Young's inequality and \(\|\Pi\|\le1\) therefore give
\[
 \|B(a,b)\|_X\le L_h\|a\|_X\|b\|_X,\qquad
 L_h=\int_0^h\sup_{\rho\ge0}\rho e^{-\nu s\rho^2}\,ds
 =\sqrt{\frac2e}\sqrt{\frac h\nu}.
\]
The integral defines a continuous path: the last \(\delta\) units of integration contribute \(O(\sqrt\delta)\), and away from that endpoint the heat multipliers are strongly continuous.

If \(4L_h A<1\), the map \(a\mapsto G+B(a,a)\) preserves the closed ball of radius \(2A\) and has Lipschitz constant at most \(4L_h A\) there. Its fixed point preserves Fourier conjugation symmetry and the divergence constraint, hence gives a real divergence-free velocity. Uniqueness holds among all \(X\)-solutions: on a subinterval of length \(\ell\) where two solutions start equal and have norms at most \(M\), their difference has norm at most \(2L_\ell M\) times itself. Subdivision gives uniqueness on the common interval.

**Compatibility with smooth finite-energy evolution.** The lifespan above does not require smallness of an \(L^2\) or higher derivative norm. To see that the construction nevertheless preserves finite energy, freeze the fixed point \(a\) in \(z\mapsto G+B(a,z)\). Young's \(L^1*L^2\to L^2\) inequality gives contraction constant \(L_h\|a\|_X<1/2\) also in \(C_t(L^1_\xi\cap L^2_\xi)\), with the maximum of the two norms. For \(L^2\) initial data and admissible force, \(G\) belongs to that space. Uniqueness in \(X\) identifies the intersection-space fixed point with \(a\).

For smoothness, take \(w_k(\xi)=(1+|\xi|)^k\) and truncate it to \(w_{k,N}=\min(w_k,N)\), \(N\ge1\). For \(k\ge1\),
\[
 w_{k,N}(\xi)\le 2^{k-1}\bigl(w_{k,N}(\eta)+w_{k,N}(\xi-\eta)\bigr).
\]
On a subinterval of length \(\ell\), put \(Y=\sup_s\|w_{k,N}a(s)\|_q\), \(q=1\) or \(2\). Applying this inequality inside the convolution and putting the unweighted factor in \(L^1\) gives
\[
 Y\le \|w_k a(\mathrm{start})\|_q
       +\ell\sup_s\|w_k\widehat f(s)\|_q
       +2^k L_\ell\|a\|_X Y .
\]
Choose \(\ell\) so the last coefficient is at most \(1/2\), independently of \(N\). Let \(N\to\infty\) and iterate over finitely many subintervals. Admissible initial data have every starting moment, so every weighted norm persists on the **same** restart interval. One higher moment controls the frequency tail and gives continuity in each weighted norm. The mild equation can now be differentiated in time: its derivative is the projected differential equation, since multiplication by \(|\xi|^2\) costs only two moments. Iteration gives all mixed derivatives, one-sided at the initial endpoint.

For \(\xi\ne0\) reconstruct pressure by
\[
 \widehat p
 =-i\frac{\xi\cdot\widehat f}{|\xi|^2}
   -\frac{\xi^\top\widehat{v\otimes v}\,\xi}{|\xi|^2}.
\]
The first term is integrable near zero because \(\widehat f\) is bounded and \(|\xi|^{-1}\) is locally integrable in three dimensions. The second is bounded in magnitude by the norm of the tensor convolution. The corresponding bounds hold for time derivatives, and all high-frequency moments are finite. Fourier inversion thus gives smooth pressure and restores the unprojected equation.

Conversely, a smooth finite-energy solution with Fourier velocity in \(C_tL^1_\xi\) on a compact interval satisfies this mild equation there. Indeed, the momentum equation makes the pressure gradient spatially tempered as a space-time distribution: velocity is bounded in \(L^2_x\) and its tensor square in \(L^1_x\). Away from \(\xi=0\) the projection annihilates this curl-free gradient, and integrating the projected Fourier equation gives the mild identity. Both sides are \(L^1_\xi\) functions, so no discrepancy supported at zero remains. The uniqueness argument then identifies the velocities. This does **not** assume that the energy fields of `NSGlobalSol` alone imply \(C_tL^1_\xi\).

For the constructed branch, the weighted \(L^2\) regularity justifies the energy identity. The pressure gradient is orthogonal to the solenoidal velocity; the convection term integrates to zero by spatial cutoffs since \(|v|^3\in L^1\). Consequently
\[
 \tfrac12\frac d{dt}\|v\|_2^2
 =-\nu\|\nabla v\|_2^2+\langle f,v\rangle.
\]
Differentiating \((\|v\|_2^2+\varepsilon)^{1/2}\) and sending \(\varepsilon\downarrow0\) gives \(\|v(t)\|_2\le\|u_0\|_2+\int_0^t\|f(s)\|_2\,ds\). The supplied `force_slice_L2_bound` makes the right side uniformly finite. Thus if the branch continues globally, the strict energy bound is not a further obstruction.

**Finite maximal time.** Take \(F\) to be the uniform force bound above. If \(4L_{T-t}(W(v(t))+(T-t)F)<1\), strictness preserves the inequality for some \(h>T-t\). Restart and uniqueness then extend the branch past \(T\). Hence for every \(t<T\),
\[
 W(v(t))\ge \frac14\sqrt{\frac e2}\sqrt{\frac{\nu}{T-t}}-(T-t)F,
\]
which implies the stated liminf.

What fails is the step from this lower bound to a contradiction. For any nonzero smooth compactly supported divergence-free \(U\), the fields \(U_\lambda(x)=\lambda U(\lambda x)\) have
\[
 W(U_\lambda)=\lambda W(U),\qquad
 \|U_\lambda\|_2^2=\lambda^{-1}\|U\|_2^2,\qquad
 \|\nabla U_\lambda\|_2^2=\lambda\|\nabla U\|_2^2 .
\]
Taking \(\lambda=(T-t)^{-1/2}\) exhibits precisely the necessary Fourier growth while the energy decreases and the dissipation is time-integrable near \(T\). These fields are a norm comparison, not proposed solutions. The restart line therefore supplies a continuation criterion but neither excludes a singularity nor constructs one.
