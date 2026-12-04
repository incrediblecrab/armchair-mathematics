REPORT:

**A periodic linearized Euler wave with a smooth periodic displacement contributes exactly zero to the proposed flux, for every smooth \(F\) with \(F(0)=0\).** For a nonzero compactly supported swirl core, the required flux is strictly negative for an explicit polynomial \(F\). Thus a wave supplying the flux must fail a specific displacement solvability condition. This does not exclude resonant waves or prove either Lean target.

Let \(T\) be the wave period, \(D=\partial_\tau+U\cdot\nabla\), and \(Z=e_z\times y\) the rotation generator. Write \(X(h)=X\cdot\nabla h\) for scalars. Then \(L=Z\cdot U\), \(m=Z\cdot W=rW_\theta\), and \(DL=0\). With \(\phi=F(L)\), the flux in the question, using full cylindrical volume \(dy=r\,dr\,d\theta\,dz\), is
\[
-\frac1T\int_0^T\!\int m\,W(\phi)\,dy\,d\tau.
\]

**Cancellation.** Let \(\xi\) solve \(\partial_\tau\xi+[U,\xi]=W\), initially without requiring periodicity or zero divergence. Set \(b=\xi(L)\), \(d=\operatorname{div}\xi\), and let \(\pi\) be the wave pressure. The linearized circulation and displacement equations give
\[
Dm+W(L)=-Z(\pi),\qquad Db=W(L),\qquad Dd=0.
\]
The first follows by dotting linearized momentum with \(Z\) and using skew-symmetry of \(\nabla Z\); the last follows by taking the divergence of the displacement equation. In particular \(D(m+b)=-Z(\pi)\). The pressure term cannot simply be dropped for a nonaxisymmetric wave.

To handle it, write \(p_U\) for the core pressure, \(H=\nabla^2p_U\), and \(\mathcal R\xi=[Z,\xi]\). Substituting \(W=D\xi-(\xi\cdot\nabla)U\) into linearized momentum and using \((U\cdot\nabla)U=-\nabla p_U\) gives
\[
D^2\xi+H\xi=-\nabla\pi.
\]
Define \(J=\int\phi\,\mathcal R\xi\cdot D\xi\,dy\). Since \(D\phi=Z(\phi)=0\), \([D,\mathcal R]=0\), and \(H\) is symmetric and rotation-equivariant, differentiation gives
\[
J'=-\int\phi\,\mathcal R\xi\cdot\nabla\pi\,dy
   =-\int Z(\pi)\bigl(F'(L)b+\phi d\bigr)\,dy .
\]
Indeed, the two discarded terms are angular derivatives of \(|D\xi|^2/2\) and \(\xi\cdot H\xi/2\), integrated with invariant weight \(\phi\). The last equality uses \(\operatorname{div}(\phi\mathcal R\xi)=Z(\operatorname{div}(\phi\xi))\). All weighted integrations by parts are localized by the compact core.

Combining this with the circulation equation yields the exact endpoint identity
\[
\frac{d}{d\tau}\underbrace{\left[
 \int \left\{F'(L)(mb+b^2/2)+\phi d(m+b)\right\}dy-J
 \right]}_{\mathcal B_F(\tau)}
 =\int m\,W(\phi)\,dy .
\]
In fact \(D(mb+b^2/2)=mW(L)-bZ(\pi)\), so the pressure terms cancel with precisely the signs displayed. If \(\xi\) is periodic, \(\mathcal B_F(T)=\mathcal B_F(0)\), proving zero flux.

**The required flux is not zero.** Choose an even integer \(q>\max(2,3/\gamma)\) and \(F(a)=a^{q-1}\). The proposed right side is \(-K_q\), where
\[
K_q=\nu(q-1)\int L^{q-2}|\nabla L|^2\,dy
       +\frac{\gamma-3/q}{2}\int L^q\,dy>0.
\]
Here \(L_{rr}-L_r/r+L_{zz}=\Delta L-2L_r/r\); the extra radial term integrates to zero because \(L^q\) vanishes on the axis and at infinity. The drift uses \(\int y\cdot\nabla(L^q)\,dy=-3\int L^q\,dy\). Strictness follows from \(L\not\equiv0\).

**Resonance requirement.** For the steady flow map \(\Phi_s\) of \(U\), existence of a smooth periodic displacement is equivalent to smooth solvability of
\[
(\Phi_T^*-I)\xi_0=\int_0^T\Phi_s^*W(s)\,ds,
\]
by integrating \(\partial_s(\Phi_s^*\xi(s))=\Phi_s^*W(s)\). A flux-supplying wave must put the right side outside this range. Moreover, for its displacement started at zero, the endpoint identity forces the exact secular growth \(\mathcal B_F(NT)=NTK_q\) for every positive integer \(N\).

The obstruction must involve a nonaxisymmetric component: for the angular mean wave, \(D\bar m=-\bar W(L)\), so \(\bar m\,\bar W(\phi)=-F'(L)D(\bar m^2/2)\) has zero space-period integral, and mean–fluctuation cross terms vanish under angle averaging. What remains unresolved is whether a nonaxisymmetric wave failing the range condition can realize the required flux for **all** \(F\). The periodic-displacement branch is ruled out; the resonant branch is not.
