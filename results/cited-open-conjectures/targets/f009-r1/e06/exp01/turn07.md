REPORT:

No counterexample was found. In fact, the prescribed search is exhausted for a structural reason: **Corollary 7.10 holds for the Klein-four action by independent sign changes on two complementary summands**, in any dimensions and for any compatible lattice gluing. This does not settle the corollary for other actions.

The exact search tested 3,394 hulls in split \(2+2\) at degree two and 1,200 hulls in split \(2+3\) at every middle degree. None had a negative multiplicity. At doubled-coordinate radius two, the both-fractional catalog gave 107 hulls for gluing rank one and 529 for rank two; their least degree-two multiplicities were respectively \(0\) and \(2\). The larger-radius searches were sampled, not exhaustive.

**An exact equality family.** Take \(M=\{(x,z;y,w)\in\mathbb Z^4:x\equiv y\bmod 2\}\), let \(h\) flip the second block and \(k\) the first, and take the hull of the orbits of
\[
(1,0;1,0),\quad (0,1;0,0),\quad (0,0;2n,1),\quad (0,0;2n,-1),\qquad n\ge1.
\]
At fixed \(x,z\) in \(mP\), put \(\ell=m-|x|-|z|\). For \(\ell\ge0\), the fiber has exactly \((2n\ell+|x|+1)(2\ell+1)\) lattice points. Summing and applying the defining determinant gives, in column order \(1,h,k,hk\),
\[
\varphi_2=(14n+4,\ 2,\ 14n,\ 6).
\]
Its multiplicities in sign order \(++,+-,-+,--\) are \((7n+3,0,7n-1,2)\). Thus the \(+-\) multiplicity stays exactly zero even as the difference between the two slice traces grows without bound.

**Why a deficit cannot occur.** Let \(P\) be any face-valid polytope for this block-sign action, centered at the fixed lattice origin. Expose a proper face \(F\) by \(u(a)+v(b)=c\), where \(c>0\). Sign symmetry gives
\[
|u(a)|+|v(b)|\le c\qquad\text{throughout }P.
\]
If a lattice orbit meets \(F\) in exactly one point, its **global** orbit sum restricts to a monomial on \(F\). The restricted global invariant linear system is therefore base-point free on the face torus, and its general member is smooth there by Bertini. The origin gives this same conclusion for \(P\) itself.

Suppose instead that no lattice orbit meets \(F\) in a singleton. A proper face cannot contain antipodes, so each lattice point of \(F\) belongs to a pair differing in exactly one block sign. Consequently every such point lies in one of the two faces
\[
F_A=P\cap\{u(a)=c\},\qquad F_B=P\cap\{v(b)=c\},
\]
both contained in \(F\) when nonempty. Now \(F_A\) is \(h\)-stable. If it had dimension greater than one, the corollary’s hypothesis would supply an \(h\)-fixed lattice point \((a,0)\) there. Its orbit meets \(F\) only at \((a,0)\), a contradiction. The same argument applies to \(F_B\) with \(k\).

Thus \(F\) is one flipped edge or the convex hull of two flipped edges. In the latter case their directions are in opposite summands, and their connecting vector is independent of both: \(u\) is constant on each edge, with respective values \(c\) and \(0\). Hence \(F\) is a tetrahedron **with all its lattice points on those two edges**.

On one edge a general invariant edge polynomial is squarefree: keeping just its endpoints gives a squarefree binomial. On the tetrahedron, after removing a monomial factor, the restriction has form \(p(U)+Wq(V)\) in three independent monomial coordinates. A singular zero would force \(q(V)=0\) by the \(W\)-derivative, then \(p(U)=p'(U)=0\), impossible for general coefficients. Squarefreeness is attainable with global orbit coefficients by keeping the vertex terms. Independence of the three exponent directions ensures the monomial coordinate map is smooth over \(\mathbb C\).

There are finitely many faces, so a general global invariant polynomial is simultaneously nondegenerate on all of them and has Newton polytope \(P\). Theorem 7.7 gives effectiveness directly, without using Remark 7.8.
