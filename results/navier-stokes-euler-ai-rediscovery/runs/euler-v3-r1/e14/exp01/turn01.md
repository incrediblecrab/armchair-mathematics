REPORT:

A six-mode seed regenerates its transverse polarizations at twice the frequency. On **one local Euler solution**, the generated \(2S\) modes make a strictly positive contribution to \(4S\). But that contribution starts at order \(t^{15}\), whereas competing interactions reach \(4S\) at order \(t^5\) with the same sign. Thus the polarization obstruction is removed, but the regenerated modes do not drive the leading transfer. This is an analytic partial result, not a Lean proof of either answer.

**Seed and exact coefficients.** Work first on the \(2\pi\)-periodic torus. Take
\[
 S=\{\pm e_1,\pm e_2,\pm e_3\},\qquad b_j=(1,1,1)-e_j,\qquad
 u_0(x)=\sum_{j=1}^3 b_j\cos x_j.
\]
The seed Fourier coefficients are real and divergence-free. Write \(Q_m\) for projection onto \(mS\), and \(B_m(x)=\sum_j b_j\sin(mx_j)\). For every even \(m\ge2\), the first nonzero Taylor coefficient is
\[
 Q_m u(t)=a_m t^{m+1}B_m+O(t^{m+3}),\qquad
 a_m=\frac{(-1)^{m/2}m}{2^m(m+1)!}.
\]
In particular, \(a_2=-1/12\) and \(a_4=1/480\).

Here is the calculation retaining all interaction trees. An order-\(n\) tree has \(n+1\) seed leaves. To reach \(me_1\) with \(m\) leaves they must all be \(e_1\), giving zero by incompressibility. The parity of the sum of the frequency coordinates rules out \(m+1\) leaves. With \(m+2\) leaves, the only noncollinear possibilities are \(m\) copies of \(e_1\) and one pair \(e_\ell,-e_\ell\), for \(\ell=2,3\). Consequently the entire leading coefficient is the sum of two planar calculations, with **no restriction on intermediate frequencies**.

For the \(x,y\) plane, the restricted velocity has planar part \((\cos y,\cos x)\) and normal part \(\theta_0=\cos x+\cos y\). The planar acceleration is \(-\nabla(\sin x\sin y)\), so the planar part is steady. The normal part has Taylor coefficients \((-L)^n\theta_0/n!\), where \(L=\cos y\,\partial_x+\cos x\,\partial_y\). To survive averaging in \(y\), the last operator must be \(\cos y\,\partial_x\). Starting from \(\cos y\), the preceding \(m\) operators must all be \(\cos x\,\partial_y\) to attain frequency \(m\) in \(x\). The resulting \(y\)-average before the Taylor sign and factorial is
\[
 \tfrac12(-1)^{m/2}\partial_x\cos^m x.
\]
Starting from \(\cos x\), the first and last operators must both be \(\cos y\,\partial_x\); the \(m-1\) intervening \(y\)-derivatives leave a factor with zero average against \(\cos y\). Since the top cosine coefficient of \(\cos^m x\) is \(2^{1-m}\), this gives \(a_m\) in the \(e_3\) polarization. The \(x,z\) plane gives the same coefficient in the \(e_2\) polarization. Their sum recovers \(b_1\); permutation gives the other axes.

**Restart test and remainder on the original solution.** Restarting from \(cB_2\) gives a \(4S\) coefficient \((2/3)c^4t^3B_4\): the restarted solution is \(c\,u(2x-\frac\pi2(1,1,1),2ct)\). Thus feeding in the actual leading child \(c=-1/12\) gives \(+t^3B_4/31104\), not zero.

For a quantitative bound on the *original* branch, write \(u=\sum U_nt^n\) and \(A=\|U_0\|_{\ell^1_\xi}=3\sqrt2\), using Euclidean vector norms. The support of \(U_n\) has radius at most \(n+1\). The projected Euler recursion therefore gives
\[
 \|U_{n+1}\|_1\le
 \sum_{j=0}^n\frac{n-j+1}{n+1}\|U_j\|_1\|U_{n-j}\|_1.
\]
Catalan majorization gives \(\|U_n\|_1\le A(4A)^n\). This yields a classical local solution by termwise differentiation: each fixed number of spatial derivatives costs only a polynomial in \(n\).

In fact \(Q_m u(t)=f_m(t)B_m\) **exactly** for even \(m\) throughout this convergence interval. Only odd Taylor orders contribute, and \(U_n(-x)=(-1)^nU_n(x)\), so these modes are sines. Incompressibility kills their longitudinal component, and permutation symmetry makes the two transverse components equal. Since \(\|B_m\|_1=A\), putting \(k=m+3\) gives, for \(0<t\le\tau=2^{-24}\),
\[
 |f_m-a_mt^{m+1}|\le2(32t)^k,\qquad
 |f'_m-(m+1)a_mt^m|\le(2k+2)32^k t^{k-1}.
\]
These follow by summing the geometric tail and its derivative, using \(4A<32\). For \(m=2,4\) both errors are less than half the corresponding leading magnitude. In particular
\[
 -t^3/8\le f_2(t)\le-t^3/24,\qquad
 t^5/960\le f_4(t)\le t^5/320.
\]
Both shell energies are strictly increasing on this interval, since \(f_m f'_m>0\).

**Separating the live child transfer from its competitors.** Let \(h(t)=Q_2u(t)=f_2(t)B_2\). Expand the Duhamel equation for \(w=(I-Q_2)u\), with velocity \(h+w\) in the quadratic term. Collect the terms having exactly four \(h\) leaves and no initial-data leaves. This is a finite substitution in the equation for the same solution, not a restart. Its \(4S\) projection is \(G(t)B_4\), where
\[
 G(t)=4\int_0^t f_2(s)\int_0^s f_2(r)\int_0^r f_2(q)^2\,dq\,dr\,ds.
\]

To see the factor \(4\), the balanced two-pair tree vanishes at \(4S\): after dividing frequencies by two, the four leaves reaching \(2e_j\) are collinear or lie in one coordinate plane. In that plane each projected pair interaction is normal, and two such fields cannot advect one another. The intermediate \(I-Q_2\) projections do not change the answer: two leaves cannot sum into \(2S\), and a three-leaf output in \(2S\) could reach \(4S\) with the remaining leaf only by a collinear, hence zero, interaction. All remaining trees are chains with the displayed common time integral. With constant input \(B_2\) that integral without the prefactor is \(t^3/6\); the restart coefficient \(2/3\) therefore gives the spatial factor \(4\).

The bounds on the live \(f_2\) now give
\[
 \frac{4t^{15}}{24^4\cdot7\cdot11\cdot15}
 \le G(t)\le
 \frac{4t^{15}}{8^4\cdot7\cdot11\cdot15}.
\]
Its exact leading term is \(t^{15}/5987520\). In particular,
\[
 0<\frac{G(t)}{f_4(t)}<\frac{t^{10}}{1000}
 \qquad(0<t\le 2^{-24}).
\]
Thus the identified child contribution reinforces the observed \(4S\) amplitude, while the net of all other transfers, \(f_4-G\), is positive and larger. The isolated restart alone would not have established either fact.

**Finite-time localization.** The nonzero signed transfers also persist on a local \(\mathbb R^3\) branch, in the sense of smooth Fourier tests around the target modes. Replace each seed atom by an even unit-mass smooth bump of radius \(\epsilon<1/4\) centered at that atom, and apply the Leray projection. The paired bumps give real solenoidal Schwartz data. The same recursion in Fourier \(L^1\) has majorant \(A[4(1+\epsilon)A]^n\), uniformly summable at \(\tau\). For each fixed \(\epsilon\), Young’s \(L^1*L^2\) inequality gives the same majorant with initial prefactor \(\|\widehat u_0\|_2\) for the \(L^2\) series, so this local branch has finite energy.

For each finite tree its Fourier measure converges weakly to the atomic calculation as \(\epsilon\to0\). In particular, intermediate sums approaching zero cause no exception: for output frequency \(k\) the bilinear symbol on solenoidal inputs can be written \(-i(k\cdot a)P_k b\), continuous at \(k=0\) with value zero. Thus convergence follows by integrating the continuous tree kernel over the shrinking input bumps. The uniform tail extends it to the solution at \(\tau\). Use a smooth cutoff agreeing with \(Q_2\) on the lattice to define the live child field. The same argument applies to its finite four-leaf Duhamel expression: the cutoff makes each child frequency compactly supported, and the time integrals are uniformly dominated.

Concretely, test the second vector component near \(me_1\) with a real smooth cutoff supported in \(B(me_1,1/4)\) and equal to one at its center, then take twice the real part after multiplication by \(i\). For \(m=2,4\) the solution tests converge to \(f_2(\tau),f_4(\tau)\); the four-child test at \(m=4\) converges to \(G(\tau)>0\). One sufficiently small \(\epsilon\) puts all three within half their respective nonzero limiting magnitudes. Both detected bands were initially empty.

This certifies a finite transfer, not a cascade: even with polarizations that regenerate exactly in the periodic calculation, the measured next shell is populated ten Taylor orders earlier by other trees. There is no estimate here making successive regenerated shells dominant on one branch, and neither `answer_P` nor `answer_notP` is proved.
