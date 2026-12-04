REPORT:

Neither `answer_P` nor `answer_notP` is proved. **The negative discarded-mode energy term survives exactly, even for the full nonlinear high-mode equation. What fails is sign control of the remaining feedback.** An arbitrarily thin occupied radial band can give positive time-integrated feedback. I also found fixed periodic data for which the first heat response gives positive interval feedback but the full response gives negative interval feedback.

**Interval identity.** Work on the \(2\pi\)-torus with normalized volume, smooth solenoidal fields, and \(N>0\). Write \(Q=P_{>N}\mathbb P\), where \(\mathbb P\) is the Leray projection, \(B(u,v)=(u\cdot\nabla)v\), and \(T(u,v,z)=\langle B(u,v),z\rangle\). Periodic integration by parts gives \(T(u,v,z)=-T(u,z,v)\). Put \(r=(\Lambda-k)w\). Then
\[
F_h=-T(w,h,\Lambda w)-T(h,w,\Lambda w)
   =kT(w,w,h)+T(w,r,h)+T(h,r,w),
\]
since \(T(h,w,w)=0\). For \(h_t-\nu\Delta h=-QB(w,w)\), \(h(a)=0\), we have \(Qh=h\). Testing with \(h\) gives
\[
T(w,w,h)=-\tfrac12\partial_t\|h\|_2^2-\nu\|\nabla h\|_2^2.
\]
Consequently,
\[
\boxed{\displaystyle
\int_a^b F_h\,dt=-\frac{k}{2}\|h(b)\|_2^2
-k\nu\int_a^b\|\nabla h\|_2^2\,dt+E_h,\qquad
|E_h|\le\frac{2}{N}\int_a^b
\|w\|_\infty\|\nabla r\|_2\|\nabla h\|_2\,dt.}
\]
Indeed, each of the two remainder pairings is at most \(\|w\|_\infty\|\nabla r\|_2\|h\|_2\) in absolute value, and Parseval gives \(N\|h\|_2\le\|\nabla h\|_2\). If the occupied modes satisfy \(\big||\xi|-k\big|\le d\), Parseval also gives \(\|\nabla r\|_2\le d\|\nabla w\|_2\). Adding \(Qf\) to the heat equation adds exactly \(+k\int_a^b\langle Qf,h\rangle\,dt\), separate from \(E_h\).

For an actual solution write \(u=w+q\), with \(w=P_{\le N}u\) and \(q=P_{>N}u\). Define \(F_{\rm all}\) by replacing \(h\) by \(q\) in \(F_h\) and including \(-T(q,q,\Lambda w)\). Its \(k\)-part is \(k[T(w,w,q)+T(q,w,q)]\). Testing the full high equation with \(q\) gives exactly the negative high-energy change and viscous loss for this part: the other two pairings \(T(w,q,q)\) and \(T(q,q,q)\) vanish. Thus
\[
\int_a^b F_{\rm all}\,dt
=-\frac{k}{2}\big(\|q(b)\|_2^2-\|q(a)\|_2^2\big)
-k\nu\int_a^b\|\nabla q\|_2^2\,dt
+k\int_a^b\langle Qf,q\rangle\,dt+E_{\rm all}.
\]
The only new remainder pairing is \(T(q,r,q)\), so
\[
|E_{\rm all}|\le\int_a^b\left[
\frac{2}{N}\|w\|_\infty\|\nabla r\|_2\|\nabla q\|_2+
\frac{\|\nabla r\|_\infty}{N^2}\|\nabla q\|_2^2\right]dt .
\]
This derivation does not assume that any later interaction has the sign of the first one.

**Thin bands do not imply negative feedback.** Take integer \(n\ge1\), \(\xi=(n,0,0)\), \(\eta=(n,1,0)\), \(\beta=\sqrt{n^2+1}\), and \(N=n+1\). Give \(w_0\) Fourier coefficients
\[
U_\xi=(0,n,-iL)/2,\qquad U_\eta=(-1,n,-iL)/2
\]
and their conjugates at the negative modes. The only modes of \(z=-QB(w_0,w_0)\) are \(\pm(\xi+\eta)\), with
\[
z_{\xi+\eta}=\frac{(in,-2in^2,0)}{4(4n^2+1)},\qquad
K=\|z\|_2^2=\frac{n^2}{8(4n^2+1)}.
\]
The unweighted transfers from \(-B(w_0,z)-B(z,w_0)\) into the two initial mode pairs are respectively
\[
C_\xi=K(3n^2-L^2),\qquad C_\eta=K(L^2-3n^2-1).
\]
Their sum is \(-K\), as the energy cancellation requires. But weighting the pairs by their radii gives
\[
F_h'(0)=nC_\xi+\beta C_\eta
=K(\beta-n)(L^2-4n^2-1-n\beta).
\]
For \(L=3n\), this is at least \(nK>0\): use \((\beta-n)(\beta+n)=1\) and \(2n\beta\le n^2+\beta^2=2n^2+1\le4n^2-1\). The occupied width is only \(1/(\beta+n)\to0\).

For the prescribed resolved field \(w=e^{\nu t\Delta}w_0\), the sign holds on **every** interval starting at zero. Put \(\alpha=\nu(2n^2+1)\), \(\delta=\nu(4n^2+1)\), \(A=e^{-\alpha t}\). Then \(h=Hz\), where \(H'+\delta H=A,\ H(0)=0\). Each transfer pairs one \(\xi\)-wave, one \(\eta\)-wave, and \(h\), so \(F_h(t)=F_h'(0)A(t)H(t)>0\) for \(t>0\). For the actual unforced solution starting at \(w_0\), \(q'(0)=h'(0)=z\); hence the same positive derivative gives positive full feedback on sufficiently short intervals. The prescribed heat evolution of \(w\) is not needed for that short-time conclusion.

**Later feedback can reverse the interval sign for fixed data.** Take \(\nu=1\), \(\xi=(1,0,0)\), \(\eta=(1,1,0)\), \(N^2=2\), and \(\sigma=\sqrt2\). Use
\[
U_\xi=(0,1,-iL),\qquad U_\eta=(-1,1,-i\rho L)/2,\qquad
\rho=6/7,\qquad L^2=(735+196\sigma)/193.
\]
Here \(w=P_{\le N}u\) is the **actual** resolved field for both comparisons; only the high response is changed. The linear-in-time coefficient of both feedbacks is
\[
\frac1{10}\left[3-4\sigma+
   L^2\left(-\frac{11}{7}+\frac{72\sigma}{49}\right)\right]=0 .
\]
The first nonzero Taylor coefficients, computed in exact arithmetic, are
\[
[t^3]F_h=\frac{261-162\sigma}{965}>0,\qquad
[t^3]F_{\rm all}=\frac{37282-32917\sigma}{125450}<0.
\]
Thus for every sufficiently small \(b>0\), \(\int_0^b F_h\,dt>0\) while \(\int_0^b F_{\rm all}\,dt<0\): each integral is its displayed coefficient times \(b^4/4+o(b^4)\) in the sense that the leading term is \(c b^4/4\).

The coefficient calculation uses ordinary time jets of the smooth local solution. With \(U_j=[t^j]u\), the recursion is
\[
(j+1)U_{j+1}=\nu\Delta U_j-\mathbb P\sum_{i=0}^j B(U_i,U_{j-i}).
\]
Take the low and high projections for \(w_j,q_j\); for \(h_{j+1}\) use \(\nu\Delta h_j-Q\sum_i B(w_i,w_{j-i})\) divided by \(j+1\). All products through \(j=3\) are finite Fourier convolutions, with \(B(U,V)_k=i\sum_{\ell+m=k}(U_\ell\cdot m)V_m\). Three facts simplify the calculation:

- In degree four in the initial amplitude, only the linear low waves and the quadratic high response contribute. Their common time factor is \(AH\) as above, so tuning the linear-in-time coefficient to zero cancels the **whole** degree-four contribution.
- Translation by \((\pi,0,0)\) negates the initial datum but leaves each spatial pairing unchanged. Odd initial-amplitude degrees therefore vanish.
- At time order \(j\) the feedback has amplitude degree at most \(j+3\). Thus the order-two coefficient also vanishes, and at order three only degree six remains. This top degree uses only the nonlinear terms of the recursion: a Laplacian uses a time order without increasing amplitude degree.

A separate test isolated the high-high term itself. For the equal-amplitude family above with \(n=\nu=1,\ N=2,\ L^2=5+\sigma+9b^2\), hold the datum fixed on each interval \([0,b]\). The limits of \(b^{-4}\int_0^b F\,dt\) for the heat response, the full mixed response without high-high, and the full response are respectively
\[
\frac{-707+511\sigma}{6400}>0,\qquad
\frac{-1804+1283\sigma}{16640}>0,\qquad
\frac{-9085+6361\sigma}{83200}<0.
\]
These come from the same jet recursion, retaining also the tuned order-one coefficient \(9b^2(\sigma-1)/40\). Unlike the preceding example, this test varies the datum with \(b\).

**Feedback is also distinct from stored energy.** At order four in initial amplitude, the full-minus-Galerkin difference in resolved half-\(\dot H^{1/2}\) energy has Laplace transform
\[
\frac{1}{(s+2\alpha)(s+\alpha+\delta)}
\left(\frac{nC_\xi}{s+2\nu n^2}
+\frac{\beta C_\eta}{s+2\nu\beta^2}\right).
\]
The prefactor is the transform of \(AH\); each modal transfer is then propagated to the endpoint with two heat factors, one from the response and one from the test mode. At \(n=\nu=1,L=3\) the undiscounted integrated feedback coefficient is \(-1/320+\sqrt2/384>0\), whereas the integrated stored-energy difference coefficient is \(-1/640+\sqrt2/1536<0\). The latter transform changes sign at \(s=(22+30\sqrt2)/7\). These are perturbative coefficients, not assertions about large-data energy growth.

**Lean status and obstruction.** The exact Lean texts with no declaration-level errors are `band_feedback_algebra` in turn 2, `band_feedback_remainder` and `band_feedback_interval` in turn 3, and `band_two_mode_sign` and `band_heat_pair_mass` in turn 4. No submitted Lean file compiled cleanly: the supplied prefix failed at `eLpNorm_mono_ae hmajor`, where the pin expected the measurability argument first. The interval lemma formalizes the scalar integration step conditional on the balance; the periodic PDE identities and Fourier tests are not Lean proofs of either requested theorem.

The unconditional sign argument is ruled out. The cancellation remains useful as a conditional estimate, but nothing here controls \(\|w\|_\infty\|\nabla r\|_2\) or absorbs \(\|\nabla r\|_\infty/N^2\) along an arbitrary trajectory. The fixed-data reversal shows that the heat response cannot predict the full sign; it does not rule out a one-sided upper estimate by another argument. None of the periodic examples is a breakdown solution or an admissible whole-space counterexample.
