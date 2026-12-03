REPORT:

Finite-time breakdown of the maximal smooth Fourier branch from the research log forces **each helicity-sign budget** to grow at least logarithmically. Write \(\Lambda=(-\Delta)^{1/2}\), let \(v_\pm\) be the curl modes satisfying \(\operatorname{curl}v_\pm=\pm\Lambda v_\pm\), and set
\[
B_\pm(t)=\|\Lambda^{1/2}v_\pm(t)\|_2^2+
             2\nu\int_0^t\|\Lambda^{3/2}v_\pm(r)\|_2^2\,dr.
\]
If the branch has finite maximal time \(T\), then for a universal \(C_*>0\) and both signs,
\[
\liminf_{t\uparrow T}\frac{B_\pm(t)}{\log(1/(T-t))}
\;\ge\;\frac{\nu^2}{3C_*^2}>0.
\]
This gives a continuation criterion even along a sequence of times. It does not settle `answer_P` or `answer_notP`; the argument below is analytic, not a new Lean proof.

**From the tail to enstrophy.** Put \(s=T-t\), \(M=\sup_{t<T}\|v(t)\|_2\), and \(Y=\|\operatorname{curl}v\|_2^2=\|\nabla v\|_2^2\). With the Fourier normalization of the log, Plancherel and Cauchy–Schwarz give
\[
\left(\int_{|\xi|>R}\frac{|\widehat v(\xi)|}{|\xi|}\,d\xi\right)^2
\le \frac{Y}{(2\pi)^3}\int_{|\xi|>R}|\xi|^{-4}\,d\xi
=\frac{Y}{2\pi^2R}.
\]
The reported tail lower bound \(\nu/4\) at \(R=(3\pi^2\nu/(128sM^2))^{1/3}\) therefore gives, at **every** sufficiently late time,
\[
Y(t)\ge \frac{\pi^2\nu^2}{8}R=c_0s^{-1/3},\qquad c_0>0.
\]

**From enstrophy to total dissipation.** Write \(D=\|\Lambda^{3/2}v\|_2^2\), \(Z=\|\Delta v\|_2^2\), and \(F=\|f\|_2\), all at the current time. Test the projected equation against \(-\Delta v\). After spatial integration by parts, the transport term involving \(v\cdot\nabla|\nabla v|^2\) vanishes by incompressibility. The remaining cubic term is bounded by
\[
C\|\nabla v\|_3\|\nabla v\|_2\|\nabla v\|_6
\le C_*\sqrt{DYZ},
\]
using \(\dot H^{1/2}\hookrightarrow L^3\) and \(\dot H^1\hookrightarrow L^6\). These tests are valid on compact time intervals of the smooth Sobolev branch. Thus
\[
Y'+2\nu Z\le 2(C_*\sqrt{DY}+F)\sqrt Z,
\qquad
(\log(1+Y))'\le \nu^{-1}(C_*^2D+F^2).
\]
The second inequality follows by maximizing the quadratic in \(\sqrt Z\) and using \((a+b)^2\le2a^2+2b^2\). Admissibility gives \(F(r)\le A/(1+r)^3\). Integrating and inserting the pointwise lower bound for \(Y(t)\) yields
\[
\int_0^t D(r)\,dr
\ge \frac{\nu}{C_*^2}
\left[\frac13\log(1/s)+\log\frac{c_0}{1+Y(0)}
                 -\frac1\nu\int_0^T F(r)^2\,dr\right].
\]

**Why both signs inherit the bound.** Orthogonality of the curl modes gives \(B_++B_-\ge 2\nu\int_0^tD\). For the difference, the helicity identity gives exactly
\[
B_+(t)-B_-(t)
=\langle u_0,\operatorname{curl}u_0\rangle+
2\int_0^t\langle f,\operatorname{curl}v\rangle\,dr .
\]
Indeed, \((v\cdot\nabla)v=\nabla(|v|^2/2)-v\times\operatorname{curl}v\) pairs to zero with \(\operatorname{curl}v\), and the viscous term gives the difference of the two sign dissipations. The force work is uniformly bounded in absolute value by \(2(\int_0^T F^2)^{1/2}(\int_0^T Y)^{1/2}\): the energy identity gives \(2\nu\int_0^tY\le\|u_0\|_2^2+2M\int_0^T F\), uniformly for \(t<T\). Hence each budget is at least \(\nu\int_0^tD-O(1)\), proving the stated liminf.

**What remains missing is an upper bound for even one sign.** To see the limitation of the estimates, take \(U=\operatorname{curl}(\phi a)\) with \(a\ne0\) constant and \(\phi\) a nonzero real radial Schwartz function supported in Fourier space on an annulus. Its two helical Fourier amplitudes have equal length, since \(\widehat U(\xi)\) is a scalar multiple of the real vector \(\xi\times a\). For the test family \(v=s^{-1/2}U(x/\sqrt s)\), the squared \(L^2\) norm scales as \(s^{1/2}\) and \(Y\) as \(s^{-1/2}\), so integrated enstrophy is finite. Yet each instantaneous sign helicity is constant and each sign dissipation is \(s^{-1}\|\Lambda^{3/2}U_\pm\|_2^2\): both budgets grow logarithmically with difference zero. This is not a PDE solution. It shows why bounded energy, finite integrated enstrophy, and bounded helicity-budget difference do not contradict the new lower bound.
