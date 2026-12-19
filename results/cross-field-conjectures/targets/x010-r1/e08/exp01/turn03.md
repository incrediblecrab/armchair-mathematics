REPORT:

**The hypothesis is dead on the entire proposed second-leaf branch.** For every \(0<\delta<1/4\) and \(1<\rho\le3\), two designs using only vertices and a fixed axis crossing mix to reproduce the planted moment pair exactly. For the original \(y=(-1,1/7)\), vertical scaling by \(\sqrt{7/3}\) gives \(s_W=L_S=2/3\), not a gap.

**One-sided dictionary test.** Write \(w_\pm=x\pm\delta(1,-3)\). For each of \(\delta=1/8,1/16,1/32\), exact enumeration as \(\rho\uparrow3\) gave the same description of the **11 distinct limit sites**: the four vertices, the four axis crossings, the unique interior root of \(K_y\) on \([h,w_+]\), and the unique interior root of each of \(K_{w_+},K_{w_-}\) on \([y,h]\), with these polynomials evaluated at rate \(3\). A root of \(K_h\) on \([w_-,y]\) converges to \(y\); none converges to \(x\). Despite losing \(x\), the limit dictionary attains \((2/3,2/7)\) in all three cases.

**Exact certificate at the actual rates.** Parameterize the proposed branch by
\[
m=\frac1{3(t-1)}>0,\qquad k=\frac1{1+2m},\qquad c=mk.
\]
Then \(y=(-3m/2,c/2)\), and \(g=(-m,0)\) is the axis crossing on \([y,h]\). For either \(z=\pm\delta\), put \(w=(u,v)=(1+z,1-3z)\) and \(\ell=v+ku+c\). At rate \(3\), use raw masses
\[
p_w=1,\qquad p_y=\frac{4v(2u-1)}{m(3-k)},\qquad
p_h=2v+cp_y,\qquad p_g=\frac{12z^2}{m},
\]
and raw conductances
\[
J_{wh}=\frac{2k(2u+3m)v}{\ell},\quad
J_{wg}=\frac{12kz^2}{\ell},\quad
J_{hg}=\frac{24kvz^2}{\ell},\quad
J_{hy}=\frac{3m}{3m+1}p_y,
\]
with all others zero. Divide masses and conductances by \(N=\ell/c=\sum_i p_i\). Symbolic substitution gives zero residual in every component of (2.1), positive listed weights, and normalized moments
\[
(A_z,B_z)=\bigl(m(1+z),\,c(1-3z)\bigr).
\]
Thus the equal mixture of the two endpoint designs gives **exactly \((m,c)\)**. At any \(1<\rho<3\), replacing the normalized cables by \(\theta J_{ij}+(1-\theta)p_ip_j\), \(\theta=(\rho-1)/2\), preserves these moments and satisfies (2.1). All sites used remain dictionary sites independently of \(\rho\).

The pair is on the **unrestricted** frontier, not merely inside the dictionary region. The opposite-side slack product
\[
(4-3u-v)(v+ku+c)\ge0
\]
holds throughout the polygon. Taking expectations and using \(Eu=Ev=Euv=0\) gives \(3kA+B\le4c\), with equality for both endpoint designs. After scaling \(v\) by \(1/\sqrt{k}\), this reads \(3A+B_{\rm scaled}\le4m\), while the dictionary mixture attains \((m,m)\). Hence the scaled capacities agree exactly for every parameter in the hypothesis. No counterexample to \(\Sigma\) results.
