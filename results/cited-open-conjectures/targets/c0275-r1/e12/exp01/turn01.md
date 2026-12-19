REPORT:

**The corank bound holds at both \(b_J=1\) and \(b_J=-1\).** The critical off-tope columns do not break the construction: each is an exact linear combination of genuine tope columns on the product-indexed rows. The interpolation inverts a matrix on a **proper** subset of \(J\), never the singular matrix on \(J\). I also get corank exactly \(2\) at both signs in an explicit \(36\times36\) example with off-tope columns. No counterexample to (2) emerged.

**Local count.** Write \(A=N|K\), \(O=N/K\), \(H=M|(K\cup\{g\})\), and \(a=\operatorname{rk}A\). Every feasible covector of \(H\) lifts to a covector of \(M\) that is still feasible, since \(g\) was retained. Its zero set in \(H\) is a subset of the lift’s independent zero set. Thus \(H\) is normal crossing, and \(H/g=A\).

There is a direct count that includes \(K=\varnothing\). In the subset expansion of \(\chi_H(t)\), pair \(X\subseteq K\) with \(X\cup\{g\}\). By the normal-crossing rank formula (13), the terms cancel for dependent \(X\); for independent \(X\) their sum is \((-1)^{|X|}(t-1)t^{a-|X|}\). Consequently the bounded feasible topes \(B\) of \(H\) satisfy
\[
 |B|=\beta(H)=\sum_{X\text{ independent in }A}(-1)^{a-|X|}
      =T_A(0,1)=\mu^+(A^*).
\]
For \(K=\varnothing\), \(H\) has just \(g\), and its unique positive tope is bounded: the local factor is \(1\), not \(0\).

**Central null rows.** Fix \(\sigma=\pm1\) and work in \(F_\sigma=\operatorname{Frac}(\mathbb Q[\mathbf b]/(b_J-\sigma))\). Any polynomial subring omitting a \(J\)-variable embeds in this field: solve for the omitted variable. In particular, for \(L\subsetneq J\), the tope matrix \(V_L=V(O|L)\) is invertible there, since its determinant has constant term \(1\).

Let \(d=\operatorname{rk}O\), \(\eta=(-1)^{d-1}\). For a tope \(p\) of \(O\), construct a row \(h_p\) as follows. For each nonzero \(D\le p\), let \(L=z(D)\subsetneq J\). Place row \(p|L\) of \(V_L^{-1}\) on the topes extending \(D\), indexed by their signs on \(L\), and sum these rows with weight \((-1)^{\dim D}\). This indexing is exact: each tope \(u\) of \(O|L\) gives the unique extension \(D\circ\widehat u\), for any covector lift \(\widehat u\).

Against a genuine column \(t\), local inversion tests \(p|L=t|L\). The resulting pairing is \(b_{\operatorname{Sep}(p,t)}\) times the alternating face sum over \(D\) passing that test. The sum is \(1\) for \(t=p\) by Euler, and \(\eta\) for \(t=-p\) since only \(D=p\) survives. Otherwise the surviving proper faces form the contractible upper filter of BLSWZ Lemma 4.3.11 for \(p,-t\). Chains grouped by their minimum \(D\) contribute \(-\mu(D,p)=-\eta(-1)^{\dim D}\) to its Euler characteristic, so adding \(p\) gives the sum \(\eta(1-1)=0\). Hence, writing \(\epsilon_p\) for a unit row,
\[
 h_pV(O)=\epsilon_p+\eta b_J\epsilon_{-p},\qquad
 k_p:=h_p-\eta\sigma h_{-p},\qquad k_pV(O)=0\quad\text{in }F_\sigma .
\]

Choose \(e\in J\), let \(T_+\) be the \(e\)-positive topes and \(P_0\) its bounded decone topes. Then \(|P_0|=\beta(O)\); simplifying parallel classes preserves both the face order and this count. For \(p\in P_0\), every nonzero \(D\le p\) has \(D(e)=+\). Thus \(h_p\) is supported on \(T_+\), and \(h_{-p}\) on \(-T_+\). Restricting the displayed row identity to \(T_+\) gives the minor
\[
 (k_p(t))_{p,t\in P_0}
 = C:=\bigl(V(O)[T_+,T_+]^{-1}\bigr)[P_0,P_0].
\]
Both the inversion and the minor survive: the matrix omits \(b_e\), and in that independent subring the matrix and \(C\) evaluate to identities at zero. This does **not** specialize \(b_J\) to zero.

**Product rows and the off-tope test.** Let \(U\) be the unbounded feasible topes of \(H\). In column order \(B,U\), set
\[
 \alpha=[\,I_B\mid -V_H[B,U]V_H[U,U]^{-1}\,].
\]
The inverse uses only \(K\)-variables and its determinant denominator has constant term \(1\); the empty block requires no inversion. Thus \(\alpha V_H[:,U]=0\).

Every pair \((t,y)\in\operatorname{Top}(O)\times\mathcal F_H\) indexes a distinct full unbounded tope: compose the infinity covector equal to \(t\) on \(J\) and zero on \(K\cup\{g\}\) with a lift of \(y\). The first covector is nonzero and witnesses unboundedness. Extend each \(k_p\otimes\alpha_y\), \(p\in P_0,\ y\in B\), by zero off these product coordinates. Its pairing with a full unbounded column \(x\) factors into the \(J\)-pairing and the \(H\)-pairing. If \(x|H\in U\), the latter vanishes.

If \(x|H\in B\), take a nonzero infinity witness \(W\le x\). Its restriction to \(H\) **must be zero**: otherwise it witnesses unboundedness of \(x|H\). Hence \(D=W|J\) is a nonzero covector of \(O\), with \(L=z(D)\subsetneq J\). Write \(s=x|J\), not necessarily a tope of \(O\), and \(v(s)_t=b_{\operatorname{Sep}(t,s)}\) for genuine row topes \(t\). The exact column identity is
\[
 v(s)=\sum_{u\in\operatorname{Top}(O|L)}c_u\,v(D\circ\widehat u),
 \qquad
 c=V_L^{-1}\bigl(b_{\operatorname{Sep}(w,s|L)}\bigr)_{w\in\operatorname{Top}(O|L)} .
\]
Indeed, every summand agrees with \(s\) outside \(L\), so the outside separator monomial factors out. On \(L\) the identity is precisely the defining solve for \(c\), evaluated at \(w=t|L\). Every column on the right is genuine and is killed by \(k_p\).

The product rows therefore annihilate **all** unbounded columns. Their minor on \(P_0\times B\) is \(C\otimes I_B\), giving the claimed corank of at least \(\beta(N/K)\mu^+((N|K)^*)\) over each residue field.

**Exact worked check.** In \(\mathbb R^3\), take the zero planes of \(z,z-1,z-2\) for \(K\), and of \(x,x-1,y,x+y-3\) for \(J\). This is normal crossing; \(K\) is a cyclic flat of three parallel normals. Give them weights \((7,11,13)\) and \((a,b,c,d)=(2,3,\sigma/30,5)\), respectively. The predicted corank bound is \(1\cdot2=2\). For the off-tope \(s=(+,-,+,+)\), the witness has \(D=(0,0,+,+)\), and the interpolation evaluates to
\[
 v(+,-,+,+)=\tfrac9{35}v(+,+,+,+)+\tfrac{16}{35}v(-,-,+,+).
\]
For the decone \(e\) corresponding to \(y\), the product-row minor is \((-899/840)I_2\) at either sign.

One can also compute the actual rank without the constructed null rows. Of the eight unbounded planar chambers, first eliminate the six with equal last two signs. Their block is the three-state \(x\)-interval matrix tensored with \(\left(\begin{smallmatrix}1&cd\\cd&1\end{smallmatrix}\right)\), both invertible. The remaining Schur complement is
\[
 \frac{(1-c^2)(1-d^2)}{1-c^2d^2}
 \begin{pmatrix}1&-abcd\\-abcd&1\end{pmatrix},
\]
so the planar unbounded rank is \(7\). The full ten-chamber planar matrix is invertible by Corollary 6.7 since no singleton weight is \(\pm1\). Eliminating the \(2\cdot10\) chambers with unbounded \(z\)-interval leaves the nonsingular two-dimensional \(z\) Schur complement tensored with the planar unbounded block. Thus the full unbounded rank is **\(20+2\cdot7=34\) out of \(36\)** for each sign. The example checks the computation; the residue-field argument establishes the multiplicity bound without realizability.
