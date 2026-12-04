REPORT:

No quartic \(F=(xz-y^2)^2+(x^3-z^3)+f_2+f_1+f_0\), with arbitrary homogeneous lower terms \(f_i\) of degree \(i\), satisfies `QuotientIsPolynomialRing 3 F`. The six nodes at infinity give exceptional determinant \(64\), whereas an affine-plane complement would require determinant of absolute value \(1\). This is a paper exclusion, not a Lean proof of either requested theorem.

**Nodes and normality.** Suppose the affine surface \(U=\{F=0\}\) is isomorphic to \(\mathbb A^2_{\mathbb C}\). Its projective closure \(S\) is integral: \(F\) is irreducible, and its homogenization is not divisible by the homogenizing variable \(w\). At \(w=0\) the boundary is twice the smooth conic \(C=\{xz=y^2\}\). Along \(C\) the three spatial partial derivatives of the homogenization vanish, and its \(w\)-derivative is \(x^3-z^3\). On \([x:y:z]=[s^2:st:t^2]\) this is \(s^6-t^6\), with six simple zeros, all in \(z=1\).

In that chart put \(u=x-y^2\) and
\[
v=x^3-1+w f_2(x,y,1)+w^2 f_1(x,y,1)+w^3 f_0.
\]
The equation is exactly \(u^2+wv=0\). At each root \(y=a\), holding \(u,w\) fixed gives \(\partial v/\partial y=6a^5\ne0\). Thus \((u,w,v)\) are local analytic coordinates and each point is an ordinary node, independently of the lower terms. There are no affine singularities under the assumption on \(U\). Hence \(S\) is regular in codimension one and, being a hypersurface, satisfies \(S_2\); it is normal.

**Resolution.** Blow up each node to obtain \(Y\). The three strict-transform charts of \(u^2+wv=0\) have equations \(U^2+V=0\), \(U^2+W=0\), and \(1+WV=0\), respectively, so \(Y\) is smooth. Each exceptional curve \(E_i\) is the smooth projectivized tangent conic. In the \(v\)-chart, \(u=vU\) and \(w=-vU^2\): the strict transform \(\widetilde C=\{U=0\}\) meets \(E_i=\{v=0\}\) once transversely. Consequently the pulled-back hyperplane divisor is
\[
H=2\widetilde C+\sum_{i=1}^6E_i.
\]
The exceptional curves are disjoint, and \(H\cdot E_i=0\) since a hyperplane representative can avoid the node. Thus \(E_i^2=-2\).

**Integral determinant obstruction.** Write \(D=Y\setminus U\). Its components form a Picard basis: every divisor restricts to a principal divisor on \(U\), and a principal relation supported on \(D\) would restrict to a unit on \(U\), hence a constant. Unimodularity needs a separate justification. The triangulable pair \((Y,D)\) has \(Y/D\) homeomorphic to the one-point compactification of \(\mathbb C^2\), namely \(S^4\). Thus \(H_3(Y,D;\mathbb Z)=H_2(Y,D;\mathbb Z)=0\), so \(H_2(D;\mathbb Z)\to H_2(Y;\mathbb Z)\) is an isomorphism. The component classes freely generate \(H_2(D;\mathbb Z)\) because the curves meet only at points. Integral Poincaré duality therefore makes their intersection matrix \(G\) unimodular.

In general, replacing \(\widetilde C\) by \(H=m\widetilde C+\sum b_iE_i\) while retaining the \(E_i\) changes the Gram determinant by a factor \(m^2\). The new matrix is block diagonal with blocks \(H^2=d\) and \(E=(E_i\cdot E_j)\). Hence \(d|\det E|=m^2|\det G|=m^2\). Here \(d=4\), \(m=2\), and \(E=-2I_6\), giving the contradiction \(4\cdot64=4\).

The same calculation excludes any cubic term meeting the smooth boundary conic transversely. It rules these quartics out **as counterexamples** by disproving the quotient hypothesis; it does not decide `P`.
