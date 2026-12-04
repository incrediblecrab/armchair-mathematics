`P` is the characteristic-zero **Abhyankar–Sathaye embedding conjecture**. I know no Lean proof of either `answer_P` or `answer_notP`. The case \(n=1\) is elementary, \(n=2\) is the Abhyankar–Moh–Suzuki theorem, and the unrestricted case is open already for \(n=3\). A relevant positive result of Sathaye and Russell is the three-variable case in which \(F\) has degree one in one variable.

Of the proposed attacks, the infinity test has a concrete limitation: **its bad locus can be nonempty even for a coordinate, witnessed by a path entirely in the zero fiber**. The substitution search also admits a filter that rules out whole families without a Gröbner computation.

**1. Generic charts.** Write \(S=\mathbb C[t]\), \(t=F\), and \(B=S[g_1,\ldots,g_{n-1}]\subset R\) for a chart that becomes a polynomial coordinate system over \(\mathbb C(t)\). The single-root cancellation lemma is precisely
\[
B\cap(t-c)R=(t-c)B.
\]
Indeed, independence of the residues of the \(g_i\) says that \(B/(t-c)B\to R/(t-c)R\) is injective. Thus if \(d(t)X_i=P_i(t,g)\) and \(d(c)=0\), every coefficient of \(P_i(t,U)\) is divisible by \(t-c\). Cancel in the domain \(R\) and repeat to remove the full multiplicity. For \(F=z-xy\), the chart \((x,ty)\) recovers \(y\) on \(D(t)\); the chart \(((t-1)x,y)\) recovers \(x\) on \(D(t-1)\). Both recover \(z=t+xy\), and the two opens cover the base.

Bass–Connell–Wright is the applicable local-to-global theorem: a finitely presented, locally polynomial algebra is a symmetric algebra of a projective module, which here is free over \(S\). The missing input is *local polynomiality*, not patching. Even lifts of coordinates of the zero fiber need not be generic coordinates: for \(F=t\) in \(\mathbb C[t,x]\), the lift \(x+tx^2\) reduces to \(x\) but has degree two over \(\mathbb C(t)\). In dimension three, producing **just the generic chart** would suffice: clearing denominators gives affine-plane fibers on a nonempty open, and Kaliman’s general-fiber theorem then makes \(F\) a variable.

**2. Exchanged substitutions.** The exchange identifies every fiber, not just the zero fiber:
\[
D[U]/(G(U)-c)\ \simeq\ D[Z]/(E(Z)-ac),\qquad
U\longmapsto q(Z)+c,\quad Z\longmapsto aU .
\]
Thus the critical-point search can equivalently look for a singular member \(E-ca=0\) of the pencil. No critical point of \(G\) lies over \(a=0\), since \(G_U=1-aq'(aU)\). A unit gradient-test ideal discards only this obstruction.

A useful **affine-modification filter** is to discard a candidate if the automorphism \(\sigma\) sending \(Z\) to \(E\) fixes \(a\). Indeed, for \(A=D[Z]\) one has \((a,E)=(a,Z)\), so \(\sigma\) preserves the modification algebra
\[
A[(a,Z)/a]=D[Z/a]\subset A[1/a].
\]
In the variable \(U=Z/a\), the induced automorphism sends \(U\) to \(E/a=U-q(aU)=G\). This proves \(G\) is a coordinate, rather than merely showing its gradient test fails. It applies to the proposed control: the shear word fixes \(x\), and the exchanged polynomial is visibly linear in \(y\).

**3. Infinity in dimension three.** The Malgrange–Rabier criterion, in the generalized-critical-value framework of Kurdyka–Orro–Simon, gives the needed **sufficient** condition. The polynomial quotient makes the zero fiber smooth, so \(0\) is not an ordinary critical value. If it is not an asymptotic critical value either, nearby general fibers are diffeomorphic to \(\mathbb C^2\). Ramanujam’s characterization makes those smooth affine surfaces algebraic affine planes; Kaliman then applies.

For a sharper calibration than a reducible fiber, take
\[
F=x^2y+z(1+xz)^2.
\]
This **is a coordinate**: modulo \(x^2\), \(p(T)=T(1+xT)^2\) has two-sided composition inverse \(d(T)=T-2xT^2\), exactly the certificate in the supplied `coordinate_of_inverse_mod`. Yet along \(v_s=(s,0,-1/s)\),
\[
F(v_s)=0,\qquad \nabla F(v_s)=(0,s^2,0),\qquad
\|v_s\|\,\|\nabla F(v_s)\|\longrightarrow0 .
\]
Consequently the proposed graph closure meets infinity above \((0,0)\), although every fiber is an affine plane. This rules out deducing emptiness of that closure from the polynomial-quotient hypothesis alone; it does not rule out proving topological triviality by a weaker criterion.
