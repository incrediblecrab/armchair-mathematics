REPORT:

Neither `answer_P` nor `answer_notP` is proved. The power-basis search has a stronger obstruction than the 81 rejections: **for the proposed \(U,V\), no polynomial \(h\) of any degree generates \(\mathbb C[s,t]\) over \(\mathbb C[U,V]\)**, for any \(\alpha,\beta\in\mathbb C\).

**Exact determinant certificate for all 81 triples.** Put \(L=1-\alpha b\) and \(K=L^2-\beta b\). Map \(s\mapsto-b\) and \(t\mapsto\bar t\) in the two-dimensional algebra \(E=\mathbb C[t]/(t^2+Lt+K)\). Since \(\bar t^3=\beta b\bar t+LK\), the images are
\[
U=-b^3-K,\qquad V=LK+b^2-b,\qquad h=-ab.
\]
Thus the fiber at this explicit integer base point surjects onto \(E\), while \(1,h,\ldots,h^8\) map only to scalars. The basis determinant vanishes there. This certificate works even when the quadratic has a repeated root. The calibration, by contrast, gives the monic relation \(V-(U-T^3)^3-T^2\), a graph coordinate since it is \(V\) minus a polynomial in \(U,T\).

**Why higher-degree \(h\) cannot repair these base maps.** Suppose \(\mathbb C[U,V,h]=\mathbb C[s,t]\). Consider pairs
\[
(s_\pm,t_\pm)=(x\pm d,\ y\pm zd).
\]
Write \(\Delta f=(f(s_+,t_+)-f(s_-,t_-))/(2d)\) as a polynomial, so its value at \(d=0\) is the directional derivative. The equation \(\Delta U=0\) gives
\[
d^2=-3x^2-(2z+\alpha)y-\alpha zx-z.
\]
After this substitution, \(\Delta V=0\) becomes
\[
G=3z(y^2-z^2x^2)+Ax+By+C=0,
\quad
A=2+\beta z-\alpha z^4,\quad B=\beta-\alpha z^3-2z^4,\quad C=1-z^4.
\]
Since \(\Delta h\) is even in \(d\), the same substitution gives a polynomial \(H(x,y,z)\). It is nowhere zero on \(G=0\): for \(d\ne0\), vanishing would identify two distinct points under all three generators; for \(d=0\), the direction \((1,z)\) would annihilate all three generators but not \(s\).

Over \(L_0=\mathbb C[z,z^{-1}]\), put \(X=x-A/(6z^3)\), \(Y=y+B/(6z)\). Completing the squares gives the equation \(uv=D\), where
\[
u=Y-zX,\quad v=Y+zX,\qquad
D=\frac{z^2B^2-A^2-12z^3C}{36z^4}.
\]
The numerator has constant term \(-4\) and leading term \(4z^{10}\), so \(D\) is nonzero and not a Laurent unit.

Every unit of \(L_0[u,v]/(uv-D)\) belongs to \(L_0^\times\). Indeed, over \(\mathbb C(z)\) it is a Laurent monomial \(c(z)u^j\). Evaluating on the two sections \((u,v)=(1,D),(D,1)\) shows that both \(c(z)\) and \(c(z)D^j\) are Laurent units, forcing \(j=0\). By the Nullstellensatz, the nowhere-zero \(H\) is a unit, hence \(H=c z^k\) for \(c\in\mathbb C^\times\).

In fact \(k=0\). The fiber at \(z=0\) is the nonempty line \(2x+\beta y+1=0\), and \(H\) is regular and nowhere zero there. The identity \(H=c z^k\), after clearing negative powers, extends to that fiber because \(z\nmid G\), so localization at \(z\) is injective on \(\mathbb C[x,y,z]/(G)\). Specialization rules out both \(k>0\) and \(k<0\).

Thus the divided difference of \(h\) normalized by \(s_+-s_-\) is a nonzero constant. Swapping \(s,t\), \(U,V\), and \(\alpha,\beta\) proves the same for normalization by \(t_+-t_-\). But the latter divided difference is the former divided by \(z\), and \(z\) varies freely in \(\mathbb C^\times\). This contradiction rules out every \(h\).

There is therefore no surviving characteristic polynomial to test for an off-fiber critical point **as a power-basis candidate for these \(U,V\)**. The argument does not exclude other finite plane maps or settle `Problem.P`.
