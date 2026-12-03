REPORT:

The Euler-characteristic test rules out **every cubic in three variables with an off-fiber critical point** as a polynomial-plane quotient. More precisely, if \(F\) is such a cubic, \(V(F)\) is smooth, and every \(F-c\) is irreducible, then \(\chi_c(V(F))\ne1\). A polynomial-plane quotient would satisfy all three conditions: smoothness, fiber irreducibility by `allFibers_irreducible`, and Euler characteristic \(1\).

Translate the critical point to the origin and scale \(F\) to write \(F=1+Q_2+Q_3\), with \(Q_i\) homogeneous of degree \(i\). Write \(X=V(F)\) and \(\chi=\chi_c\). If \(Q_2=0\), radial projection makes \(X\) a three-sheeted cover of \(\mathbb P^2\setminus V(Q_3)\), so \(3\mid\chi(X)\). Otherwise \(Q_2,Q_3\) are coprime: a common factor would factor \(F-1\) with nonconstant cofactor. Thus \(Z=V(Q_2,Q_3)\subset\mathbb P^2\) is finite. With \(C=V(Q_3)\) and \(\Delta=V(4Q_2^3+27Q_3^2)\) taken reduced, the ray equation \(1+t^2Q_2+t^3Q_3=0\) has three distinct roots off \(C\cup\Delta\), two on \((C\cup\Delta)\setminus Z\), and none on \(Z=C\cap\Delta\). Euler integration gives
\[
\chi(X)=9-\chi(C)-\chi(\Delta)-\#Z.
\]

To rule out equality with \(1\) without classifying the discriminant sextics, consider the projective closure \(S=V(w^3+wQ_2+Q_3)\). If \(S\) is smooth, then \(\chi(S)=9\): its tangent bundle has \(c_2=3H^2\), and \(\int_S H^2=3\). The reduced cubic \(C\) has at most three components, each with normalization of Euler characteristic at most \(2\); identifying points under normalization cannot increase Euler characteristic. Hence \(\chi(X)=9-\chi(C)\ge3\).

This also verifies the proposed cross-check. For \(Q_2=\sum x_i^2,\ Q_3=\sum x_i^3\), the Fermat cubic at infinity is smooth. At an affine critical point each \(x_i\) is \(0\) or \(-2/3\), so \(F=1+4k/27\ne0\), where \(k\) counts the nonzero coordinates. Thus \(S\) is smooth and \(\chi(X)=9-0=9\). The conic and cubic meet transversely: proportional gradients would force all nonzero coordinates equal, incompatible with \(Q_2=0\). Hence \(\#Z=6\) by Bézout, and the ray formula gives \(\chi(\Delta)=-6\).

**If \(S\) is singular**, its singular point \(p\) must be at infinity since \(X\) is smooth. There \(Q_2(p)=0\) and \(\nabla Q_3(p)=0\). Choose linear coordinates with \(p=[0:0:1:0]\) in \([x:y:z:w]\). These vanishings remove the \(z^2\) term from \(Q_2\) and all terms divisible by \(z^2\) from \(Q_3\). Consequently
\[
F=h(x,y)+z\,d(x,y),\qquad \deg d\le2,\quad d(0)=0,\quad h(0)=1,\quad dh(0)=0.
\]

Suppose first \(d\ne0\). Put \(D=V(d)_{\rm red}\) and \(E=D\cap V(h)\) in \(\mathbb A^2\). On every irreducible component \(B\) of \(D\), \(h\) is nonconstant: if \(h|_B=c\), the equation of \(B\) divides \(F-c\), and the cofactor still depends on \(z\). In particular \(E\) is finite. Projection along the lines through \(p\) gives one point over \(\mathbb A^2\setminus D\), an affine line over each point of \(E\), and nothing elsewhere. Therefore
\[
\chi(X)=1-\chi(D)+\#E.
\]
In fact **\(\#E>\chi(D)\)**. Choose a component \(B\) through the origin. A line or irreducible affine conic is either \(\mathbb A^1\) or \(\mathbb G_m\): for a conic, remove its one or two points at infinity from its smooth projective completion. On \(B\), the function \(h\) has value \(1\) and zero derivative at the origin. On \(\mathbb A^1\) it must therefore have at least two distinct zeros: a nonconstant polynomial with just one zero is \(a(t-b)^m\), whose derivative never vanishes away from that zero. On \(\mathbb G_m\) it must have at least one zero, since a nonconstant Laurent unit \(at^m\) has nowhere-vanishing derivative. In either case \(\#(E\cap B)>\chi(B)\). Any additional component is a line on which \(h\) has at least one zero. Adding that line preserves the strict inequality: a shared zero is subtracted from the point count only if the intersection point is also subtracted from the Euler characteristic. Thus \(\chi(X)\ge2\).

Finally, if \(d=0\), then \(X\) is an affine plane curve times \(\mathbb A^1\). The curve is smooth in the affine chart since \(X\) is smooth. Its projective plane cubic closure is also smooth at infinity: there the binary form \(Q_3\) vanishes, and the \(w\)-derivative is \(Q_2\), which cannot vanish at the same point because the binary forms are coprime. The closure therefore has genus one. Removing its nonempty set of points at infinity gives negative Euler characteristic, unchanged by the product with \(\mathbb A^1\).

This exhausts the normalized cubic critical-point search space. The argument does not address higher degrees or produce a coordinate completion; neither `answer_P` nor `answer_notP` is proved.
