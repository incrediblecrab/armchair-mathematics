REPORT:

The swirl shell **can match the affine pressure on the entire unit ball**, modulo a constant. For the cutoff below, however, the match fails at the first time derivative: \(\partial_t(p-p_{\rm aff})|_{t=0}\) has a nonzero degree-six harmonic on that ball. This persists after smoothing the cutoff and retuning the shell to keep the initial match exact. Neither `answer_P` nor `answer_notP` is proved.

**Initial pressure match.** Write \(R=|x|\), \(r=\sqrt{x_1^2+x_2^2}\), \(\mu=x_3/R=\cos\theta\), \(D=R\partial_R\), and let \(P_j\) denote the Legendre polynomial. Use the affine model with swirl parameter one:
\[
Lx=(-x_1/2-x_2,\ x_1-x_2/2,\ x_3),\qquad
u_{\rm aff}=\frac{Lx}{1-t},\qquad
p_{\rm aff}=\frac{5r^2/8-x_3^2}{(1-t)^2}.
\]
At \(t=0\), its pressure is \(R^2(1/12-13P_2(\mu)/12)\).

Take the cutoff velocity in spherical components to be
\[
(u_R,u_\theta,u_\phi)=R(U,\sin\theta\,T,\sin\theta\,f),\qquad
U=fP_2,\quad T=-(3f+Df)P_2'/6,
\]
where \(f=1\) on \(R\le1\) and \(f=0\) on \(R\ge2\). The Legendre equation gives \((D+3)U+2\mu T-(1-\mu^2)\partial_\mu T=0\), so the cutoff is solenoidal. It equals \(Lx\) on the ball.

Put \(d=Df,\ e=D^2f\). The source \(S=-\Delta p=\operatorname{div}((u\cdot\nabla)u)\) has only degrees \(0,2,4\): the radial acceleration divided by \(R\) is even of degree at most four in \(\mu\), and the polar acceleration divided by \(R\sin\theta\) is odd of degree at most three. Projecting their divergence gives
\[
 S_2=(43fd+3fe+3d^2-de)/21,\qquad
 S_4=4(6fd-3fe+11d^2+de)/35 .
\]
Inside the ball the source agrees with the affine source. Thus the pressure mismatch there is a constant plus regular solid harmonics of degrees two and four. Before adding the shell, their coefficients in the *pressure* are
\[
 q_j^{\rm cut}=\frac1{2j+1}\int_1^2 R^{1-j}S_j(R)\,dR,\qquad j=2,4.
\]

Now add the disjoint pure swirl \(u_\phi=rh(R)\sqrt{F(\mu)}\), where \(0\ne h\in C_c^\infty((3,4))\) and \(F=A+c_2P_3'+c_4P_5'\). There is no cross stress at \(t=0\). To compute its pressure on the axis, expand the Newtonian kernel there in \(R^{-j-1}P_j(\mu)\). The azimuthal Hessian entry of this term is
\[
 R^{-j-3}[-(j+1)P_j-\mu P_j']=-R^{-j-3}P_{j+1}'.
\]
Consequently the shell adds to the \(j\)-th solid harmonic the coefficient
\[
 -\tfrac12 J_j\int_{-1}^1(1-\mu^2)P_{j+1}'F\,d\mu,\qquad
 J_j=\int R^{1-j}h^2\,dR .
\]
Derivative Legendre orthogonality gives exactly \(-12c_2J_2/7\) and \(-30c_4J_4/11\), with no higher terms. Since \(1=P_1'\), increasing \(A\) affects only the constant pressure and can make \(F\) strictly positive everywhere. Axisymmetry and regular harmonicity make these axis coefficients the coefficients on the entire ball.

For an exact calculation, on \(1<R<2\) take
\[
 s=(R^3-1)/7,\qquad f=1-35s^4+84s^5-70s^6+20s^7 .
\]
The splice is \(C^3\); smoothing is addressed below. Polynomial integration gives
\[
 q_2^{\rm cut}=-43/210,\qquad
 q_4^{\rm cut}=253699180879903272/1159078483937431057 .
\]
The choices
\[
 c_2J_2=41/80,\qquad c_4J_4=42283196813317212/526853856335195935
\]
therefore give the desired coefficients \((q_2,q_4)=(-13/12,0)\). In particular Euler's equation gives \(w:=u_t|_0=Lx\) throughout the ball.

**First unmatched derivative.** Use the Newtonian pressure derivative with stress \(u_iw_j+w_iu_j\). The correcting shell makes **no direct contribution**: \(u\) is purely azimuthal there and \(w_\phi=0\), since neither the axisymmetric pressure gradient nor the convection of pure swirl has an azimuthal component. The mixed azimuthal–meridional entries of the axial kernel Hessian vanish. The shell's *indirect* effect on \(w\) in the cutoff annulus must still be included.

Specifically, write \(p_j=R^2Q_j\) for the radial pressure coefficients on \(1<R<2\). Initial matching supplies both inner boundary values:
\[
 (D+2-j)(D+j+3)Q_j=-S_j,\qquad Q_j(1)=q_j,\quad DQ_j(1)=0 .
\]
For \(j=2,4\), the radial coefficients of \(w/R\) are \(k_j=-a_j-(D+2)Q_j\), where the radial convection coefficients are
\[
 a_2=(-d^2+12df+49f^2)/42,\qquad a_4=2d(d+9f)/35 .
\]
Thus \(w/R=(W,\sin\theta\,V,\sin\theta\,H)\) in spherical components, with
\[
 W=\sum_{j=2,4}k_jP_j,\qquad
 V=-\sum_{j=2,4}\frac{(D+3)k_j}{j(j+1)}P_j',\qquad
 H=f^2+\tfrac12fd(1-\mu^2).
\]
Here \(V\) follows from incompressibility; there is no degree-zero radial velocity because the flux through every sphere is zero.

For reproducibility, set \(b=1-\mu^2\) and \(P=P_l\). Contracting the kernel Hessian with the differentiated stress gives the annular contribution \(\int_1^2R^{1-l}M_l\,dR\), where
\[
 M_l=\int_{-1}^1\!\left[
 (l+1)(l+2)P UW+(l+2)P'b(UV+TW)
 +b\big(bP''-\mu P'-(l+1)P\big)TV-bP_{l+1}'fH
 \right]d\mu .
\]
In particular \(M_6=\frac{112}{429}(Df)(D-2)k_4\). Odd degrees vanish by parity. For \(l>6\), integration by parts on the derivative terms leaves \(P_l\) paired with a polynomial of degree at most six; the factors \(b,b^2\) kill the boundary terms.

The inner-ball stress also matters for degree two. There \(u=w=Lx\). The quartic part of the Newtonian potential of \(y_i y_j\mathbf1_{|y|<1}\) is
\[
 -R^2x_ix_j/14+\delta_{ij}R^4/140:
\]
its negative Laplacian is \(x_ix_j\), and the remaining regular harmonics have only degrees zero and two. Contracting two derivatives with the stress \(2(Lx)\otimes(Lx)\) gives quadratic pressure derivative \(R^2(1/6-67P_2/105)\). Subtracting \(2p_{\rm aff}(0)\) therefore adds \(-67/105+13/6\) to the annular degree-two discrepancy and nothing to degrees four or six.

The resulting discrepancy, up to a spatial constant, is \(\sum_{l=2,4,6}\delta_lR^lP_l(\mu)\):

| \(l\) | Exact \(\delta_l\) for the splice | Approx. |
|---|---:|---:|
| 2 | \(67849797251734964541178152319720999/56313703630992238265684087507339070\) | \(1.20485\) |
| 4 | \(-6782869119900935463641459125802027136/15815266164166674436569011006140252445\) | \(-0.42888\) |
| 6 | \(-240907317398395571672925387840614275776/1112861067332468302907691348027728931515\) | \(-0.21648\) |

These are exact polynomial integrations: for each source monomial \(s_iR^i\), use the particular solution \(-s_iR^i/[(i+2-j)(i+j+3)]\) for \(Q_j\), add the two homogeneous powers \(R^{j-2},R^{-j-3}\) to meet the boundary values, then integrate \(M_l\) termwise. No resonant source monomial occurs.

Finally, approximate the splice in \(C^3\) by smooth cutoffs still equal to one on \(R\le1\) and zero on \(R\ge2\), by slightly compressing the transition before mollifying. Retune \(c_2,c_4\) by the same two moment equations. The source coefficients converge uniformly; the radial ODE with the **same matched inner values** gives convergence of \(Q_j,DQ_j,D^2Q_j\) on \([1,2]\). Hence all three discrepancy integrals converge. In particular one obtains smooth compactly supported, and thus admissible, data with **exact initial pressure match and \(\delta_6<-1/5\)** on the local classical Euler branch. Its \(\partial_t\nabla p\) differs from the affine one, so its second velocity time derivative already differs on the ball.

This rules out exact affine persistence for these matched cutoffs. Changing the strength or radial placement of the disjoint pure-swirl shell while preserving the match cannot repair that derivative: the annular ODE already has fixed inner values, and the shell has zero direct differentiated-pressure contribution. It does not rule out a different evolving exterior or establish any finite-time singularity.
