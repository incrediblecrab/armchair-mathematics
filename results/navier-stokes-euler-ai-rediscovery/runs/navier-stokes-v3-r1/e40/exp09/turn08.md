REPORT:

Both torque signs pass the number-four scalar compatibility test for a suitable completion of the prescribed cubic jet of \(h\). Exact rational computation verified the primary equations through degree seven and the orbit-corrected scalar test through degree eight. There is also a formal recursion showing why no higher scalar resonance need obstruct this choice. Neither `answer_P` nor `answer_notP` is proved.

**Torque on the full kernel.** Write \(J=(1+2x)^{-1}\), \(\Omega=(1-5h)J-\tfrac12\), and use contravariant components \((a,Jd,b)e^{2i\theta}\) for the complex wave. The degree-two primary equations on degree-three jets have rank \(22\) on \(40\) complex coefficients. On their kernel,
\[
B(0)=0,\qquad B_y(0)=-2i\beta,\qquad \beta=B_x(0),
\]
and \(a(0),b(0),\beta\) are independent. At the ring, the \(x,y\) components of the amplitude of \(Z=\operatorname{curl}W+5W\) are \(4i\beta,2\beta\), respectively. Thus the mean torque for the real wave is
\[
\tfrac12\Re\!\left(b(0)\overline{4i\beta}-a(0)\overline{2\beta}\right)
=-\Re\!\left((a(0)+2ib(0))\bar\beta\right).
\]
In particular, its sign is not fixed by the primary equations.

Prolongation gives a genuine restriction on the background. Writing \(h_{ij}=[x^iy^j]h\), a nonzero \(\beta\) requires
\[
h_{04}+\tfrac43h_{22}+16h_{40}=\tfrac{353}{36}.
\]
A completion violating this equality cannot produce the ring torque. One passing quartic is \(5x^4/36-7x^2y^2/2+49y^4/4\).

**First number-four resonance.** Put \(L_4=-h_y\partial_x+h_x\partial_y+4i\Omega\), and let \(S\) be the number-four amplitude of \(W\cdot\nabla(Be^{2i\theta})\) in complex-mode normalization. On the coefficient basis \(1,y,x,y^2,xy,x^2\), the left cokernel of the degree-two truncation of \(L_4\) is spanned by
\[
(55/3,\ 13i/3,\ 79/12,\ -1/4,\ i/2,\ 1).
\]
Thus testing only the homogeneous quadratic part of the source would omit orbit corrections. For the passing quartic, \(\beta=1,\ b(0)=0,\ a(0)=\epsilon\in\{-1,1\}\), the joint linear solve gave
\[
S=\epsilon(1-4x+11x^2/2-10y^2)+O(3),\qquad C=i\epsilon/2 .
\]
Indeed \(L_4C+S=O(3)\). The joint matrix had rank \(37\) and shape \(48\times56\); direct substitution verified all residual coefficients and both ring normalizations.

**Why the scalar test can continue formally.** The following argument concerns formal power series, not convergent fields. Choose the unspecified higher coefficients of \(h\) by setting
\[
h=H=q^2/4+y^2,\qquad x=q+\tfrac{25}{3}y^2+c(H).
\]
Put \(z=q+2iy,\ w=q-2iy,\ s=y/i,\ D=z\partial_z-w\partial_w\), and \(\gamma=1+c'(H)q/2\). Then \(H=zw/4\), and meridional transport is \(iD/\gamma\): indeed \(\dot q=-2y/\gamma,\ \dot y=q/(2\gamma)\).

Choose \(c\) so \(G=\gamma(\Omega-\tfrac12)\) has no diagonal monomials \(z^kw^k\). Adding \(tH^k\) to \(c\) changes \(G\) first at degree \(2k\), by
\[
-2tH^k-ktq^2H^{k-1}.
\]
Since the diagonal part of \(q^2\) is \(2H\), the diagonal change is \(-2(k+1)tH^k\). This uniquely determines each coefficient in turn. The first two are \(-4/3,755/36\); the resulting \(h\) has the prescribed cubic and the passing quartic above.

Now solve \(-DT=G\) by division on off-diagonal monomials, taking the diagonal of \(T\) zero. Set
\[
\ell=c'(H)s,\quad \xi=ze^{-\ell},\quad \eta=we^\ell,\quad \theta'=\theta-iT.
\]
Because \(D\ell=1-\gamma\), the background velocities in these coordinates are \((i\xi,\tfrac12,-i\eta)\). The volume form is \((i/4)d\xi\wedge d\theta'\wedge d\eta\), since the Jacobian of \((\xi,\eta)\) relative to \((z,w)\) is \(1-D\ell=\gamma\). Consequently \(Z=8i e^{2i\theta'}\partial_\xi\) is divergence-free, and contracting the volume form first with \(V\), then with \(Z\), gives \(d(\eta e^{2i\theta'})\). This supplies the primary cross-product equation with \(B=\eta e^{2T}\) and \(\beta=1\).

Write the physical-coordinate amplitudes of \(Z,W\) as \((iZ_1,Z_2,Z_3)\), \((iA,Jd,b)\). To solve \(\operatorname{curl}W+5W=Z,\ \operatorname{div}W=0\), prescribe \(A,b\) on \(s=0\), initialize \(d\) there by \(d_x=Z_3-2JA-5b\), and recur in \(s\):
\[
 A_s=(1+2x)(Z_2+b_x)-5d,\qquad b_s=A_x+2Jd,\qquad d_s=Z_1-2b-5A .
\]
The remaining constraint persists: the \(s\)-derivative of \(d_x+2JA+5b-Z_3\) is \(Z_{1,x}+2Z_2-Z_{3,s}=0\) by solenoidality of \(Z\).

Finally, \(L_4C=-S\) is equivalent to
\[
(D+2)(e^{-4T-2\ell}C)=i\gamma e^{-4T-2\ell}S .
\]
The obstructions are therefore precisely the coefficients \(z^kw^{k+2}\) on the right, **including** the time and angular corrections. To adjust the one at degree \(m=2k+2\), add homogeneous Cauchy data \((\delta A,\delta b)=(x^m,-x^m)\) on \(s=0\), with \(\delta d(0)=0\). The recursion gives leading terms \(((x-s)^m,-(x-s)^m)\), with \(\delta d=O(m+1)\): at leading order \(A_s=b_x,\ b_s=A_x\). Since \(B=x+2s+O(2)\), the change of \(S/i=A B_x-b B_s+2JdB\) starts with \(3(x-s)^m\). The correcting weight has constant term one and \(x-s=(3z+w)/4+O(2)\). Hence the slope of the weighted \(S/i\) residue is
\[
3\binom{m}{k}3^k/4^m\ne0 .
\]
One multiple cancels that residue without changing any lower degree or the torque. Iterating determines compatible formal jets; all nonresonant coefficients of the scalar primitive follow by division by \(a-b+2\) on \(z^aw^b\). The exact computation checked the four residues \(k=0,1,2,3\) separately for a driven wave and a homogeneous variation, so the latter can be phased to give either torque sign with \(B\) fixed.

This closes the **formal scalar obstruction test**, not the construction of a number-four vector correction. There is no convergence estimate, no vanishing integral proved on an actual noncentral orbit, and no singular Navier–Stokes trajectory. No new Lean theorem deciding \(P\) was established.
