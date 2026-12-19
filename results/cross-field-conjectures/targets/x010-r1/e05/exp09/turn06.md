REPORT:

**No counterexample.** For the specified polygon, the full dictionary attains the unrestricted optimum of \(\min(A,5B/11)\) at every \(\rho\ge16\). The three shifts improve on the unshifted six sites, but the improving sites are themselves dictionary leaf roots. A certificate on the whole polygon rules out any further gain, not just gains within the shift box.

At \(\rho=16\), the reset design scores \(5/8\), and optimizing all masses and cables on the unshifted six sites gives exactly \(2295/3548\). The full dictionary has 20 sites. Its optimum \(C\) is the unique root in \((0.66419370,0.66419371)\) of the polynomial with descending coefficients
\[
(343799687630932087808,\;-974627985790891608528,\;
1035145856319739243200,\;-488177105432340953475,\;
86254124067903456000).
\]

**Attaining tree.** Keep the hubs \(H=(-1,1), D=(1/4,-31/16), R=(1,1)\). Their respective leaves \(L,M,N\) lie on the left lower side, top side, and right lower side, at abscissae
\[
u_L=\frac{\sqrt{2041}-149}{90},\qquad
u_M=\frac{64}{209},\qquad
u_N=\frac{211-\sqrt{1321}}{150}.
\]
Each solves its own hub’s equation (A.2). To reconstruct the design, give bridges \(HD,DR\) conductances \(E,G\). Set \(f_H=E(H-D)\), \(f_R=G(R-D)\), \(f_D=-f_H-f_R\). For each hub–leaf pair \((h,x)\), solve
\[
p_hh+p_xx=(f_{h,u},f_{h,v}/\rho).
\]
Choose \(E,G\) by \(\sum p_i=1\) and \(A=5B/11\); set \(J_{hx}=\rho p_xv_x/(v_x-v_h)\). All six masses and five conductances are positive, and substitution verifies (2.1) exactly.

**Upper certificate.** Put \(t=1/\rho\), \(K_h=t\det(x-h,\Lambda x)\), and \(F_0=\alpha u^2+(1-\alpha)5v^2/11+cu+dv+wuv\). Determine \(\alpha,c,d,w,e,C\) by setting \(F_0+eK_D=C\) at \(H,L\) and \(F_0=C\) at \(D,M,R,N\). Orient the cuts \(D\to M,\ H\to L,\ R\to N\). To \(F_0\) add \(eK_D\) left of the first cut, \(-K_H\) right of the second, and \(2K_R\) left of the third. These are monotone hinge contributions: the negative-side term is a positive hinge minus a rigid field.

The three cuts give four cells. On every cell edge, the endpoint gaps \(C-F\) are nonnegative and the middle quadratic Bernstein coefficient is positive. Since each cell’s \(F\) is subharmonic, this proves \(F\le C\) throughout \(P\). Continuing the same three leaf roots from \(t=0\), exact outward-rounded dyadic arithmetic certified these signs, \(0<\alpha<1\), \(e>0\), containment, and primal positivity on all of \([0,1/16]\).

The common optimum is \(5/8+1175/(2048\rho)+O(\rho^{-2})\). Thus the finite-rate correction is positive, but the dictionary captures it. After vertical scaling by \(\sqrt{5/11}\), this proves Σ for this polygon throughout the tested rate range; it does not settle Σ in general.
