REPORT:

**The hypothesis holds for every regular \(G\)-invariant lattice triangulation.** Each box orbit contributes a trivial representation in every degree in which it contributes anything. Thus a counterexample to Question 4.36 would have to admit an invariant lattice triangulation but **no regular invariant lattice triangulation**. The nonregular case is not settled by this argument.

**Exact degree of a box summand.** Let \(T\) be the triangulation, \(n=d+1\), and \(F\) the support of a box point \(u\), allowing \(F=\varnothing\) for \(u=0\). Write \(\Delta_F=\operatorname{st}_T(F)\) for the closed star and \(A_F\) for its Stanley–Reisner ring modulo the paper’s linear parameters. Set \(h_F(t)=\operatorname{Hilb}(A_F;t)\).

The interior faces of the triangulated ball \(\Delta_F\) are exactly the interior faces of \(T\) containing \(F\). Indeed, if a face omits a vertex of \(F\), its link in \(\Delta_F\) is a cone on that vertex, so the face is on the boundary. If it contains \(F\), its link in \(\Delta_F\) equals its link in \(T\). Consequently canonical-module reciprocity gives the exact identity
\[
\frac{t^n h_F(t^{-1})}{(1-t)^n}
=\operatorname{Hilb}(\omega_{\mathbb C[\Delta_F]};t)
=\sum_{\substack{B\in T\setminus\partial T\\ B\supseteq F}}
  \left(\frac{t}{1-t}\right)^{|B|}.
\]
The last equality counts monomials by their interior support. If \(r\) is the smallest cardinality of such a \(B\), the right side starts in degree \(r\), with coefficient equal to the number of minimizing cofaces. Hence
\[
\deg h_F=n-r=:e,\qquad
\dim(A_F)_e=\#\{B\in T\setminus\partial T:B\supseteq F,\ |B|=r\}.
\]
This degree calculation does not require regularity.

**An invariant in every degree through \(e\).** Choose a rational regular lifting and average it over \(G\). The average \(w\) still induces \(T\): every translated lifting satisfies the same strict lower-facet inequalities. Thus
\[
D_F=\left[\sum_{v\in\Delta_F^{(0)}}w(v)x_v\right]\in (A_F)_1
\]
is fixed by the stabilizer of \(F\). Choose any minimizing coface \(C\). Restriction to \(\Delta_C\subseteq\Delta_F\) sends each linear parameter to the corresponding linear parameter, giving a ring map \(A_F\to A_C\). **The choice of \(C\) need not be invariant.**

To compute the image, put \(s_v=(v,1)\) and \(W=\operatorname{span}\{s_v:v\in C\}\). Subtract a linear form \(\ell\) extending the homogenized lifting on the cone over \(C\); this does not change the class. The slopes on incident maximal cones now annihilate \(W\) and descend to the quotient. Their maximum is strictly convex on the transverse fan: on the relative interior of each maximal quotient cone its own slope strictly exceeds every other incident slope, by the original lower-facet inequalities. This is precisely the restricted divisor class: if \(s_v\) projects to \(b_vp_v\) with \(p_v\) primitive, its coefficient at \(p_v\) is \((w(v)-\ell(s_v))/b_v\), as follows by eliminating the variables of \(C\) in the linear parameters.

Since \(C\) is interior, the transverse fan is complete of dimension \(e\). Its cones are pointed, so the convex hull \(Q_C\) of the descended slopes is full-dimensional: otherwise its normal fan would have nonzero lineality. The toric volume formula therefore gives
\[
\deg\big((D_F|_C)^e\big)=e!\operatorname{vol}(Q_C)>0
\]
in dual quotient lattice measure. For \(e=0\), use the unit. It follows that \(1,D_F,\ldots,D_F^e\) are all nonzero **in the source** \(A_F\).

In (15), the stabilizer for grouping the \(u\)-orbit is \(H=\operatorname{Stab}_G(u)\), possibly smaller than the cone stabilizer. It fixes \(x^uD_F^j\) for every \(0\le j\le e\). By Frobenius reciprocity the orbit summand contains a \(G\)-trivial representation in each degree \(\operatorname{pr}(u),\ldots,\operatorname{pr}(u)+e\), and the degree calculation excludes all other degrees. This includes the zero box.

**Exact family check with no invariant minimizing coface.** Take the lattice free join of one unsubdivided interval \([0,2]\) and \(k\ge1\) copies of \([0,3]\) subdivided into unit intervals. Let \(G=(C_2)^k\) reflect the latter factors independently. The join triangulation is induced by heights \(0\) on the first factor and \(w(j)=j(j-3)\) on each other factor. Its only box points are zero and the height-one midpoint of the unsubdivided interval. For both, a smallest interior coface uses both endpoints of that interval and independently either \(1\) or \(2\) in each other factor. Thus there are \(2^k\) minimizing cofaces, none \(G\)-invariant. Here \(e=k\); each transverse slope interval has length \(2\), giving top intersection \(k!2^k\).

Independently, Definition 2.10 gives \(h^*(g;t)=(1+t)(1+2t)^{k-s}\) if \(g\) reflects \(s\) factors: a reflected interval has fixed-point series \(1/(1-t^2)\) and determinant \(1-t^2\). Averaging gives the trivial-multiplicity polynomial \((1+t)^{k+1}\), split between the two boxes as \((1+t)^k\) and \(t(1+t)^k\) since their closed stars coincide. For \(k=2\), the degree-two traces are \(8,2,2,0\), with sum \(12\) and trivial multiplicity \(3\).
