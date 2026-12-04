REPORT:

No counterexample emerged. The degree-two hypothesis survives a family of nonregular triangulations with **no fixed minimizing coface**, including cases of arbitrarily high top degree where \(\operatorname{rank}R=\operatorname{rank}B\). In those cases the degree-two Reynolds operator has rank exactly \(2\). Joins of the same examples exhibit the opposite behavior: the strict rank test succeeds even though \(\operatorname{rank}R<|O|\).

**Fixed-minimizer controls.** Cone the boundary of the tetrahedron with vertices \(e_1,e_2,e_3,-e_1-e_2-e_3\) from \(0\), with \(S_4\) permuting the vertices. The transverse ring is \(\mathbb Q[z]/(z^4)\). With the divisor of height one on every ray, \(L=4z\), the matrices are \(R=[1]\) and \(B=[16]\); Reynolds fixes \(z^2\). For the coordinate octahedron with signed permutations, the transverse ring is \(\mathbb Q[z_1,z_2,z_3]/(z_1^2,z_2^2,z_3^2)\). Here \(R=I_3\), \(L=2\sum z_i\), and \(B=(8,8,8)\). The primitive class \(z_1-z_2\) gives the exact certificate \(\int(z_1-z_2)^2L=-4\).

**No fixed minimizer; rank test fails.** Index modulo \(3\). Take
\[
 b_0=(1,0),\quad b_1=(0,1),\quad b_2=(-1,-1),\qquad a_i=2b_i.
\]
Let \(H=C_3\) rotate the indices. Triangulate the outer triangle by the central triangle \(b_0b_1b_2\) and the six triangles \(b_i a_i a_{i+1}\), \(b_i b_{i+1}a_{i+1}\). This triangulation is nonregular: its three chosen diagonals would require
\[
 h(a_i)+2h(b_{i+1})>2h(b_i)+h(a_{i+1})
\]
for every \(i\), impossible on summing.

For parameter \(k\ge1\), replace each \(b_i\) by the \(k+1\) points over \(b_i\) with lift coordinates \(e_1,\ldots,e_k,-\sum e_j\) in its own \(\mathbb Z^k\) block. All unspecified coordinates are zero. Over each original maximal triangle, take all lifts of each included \(b_i\), and all but one lift of each omitted \(b_i\), with every choice of omissions. This is the simplicial wedge construction: in cone coordinates, subtract the minimum coefficient in each lift block from every coefficient in that block. The residual block coefficients have a zero, and the subtracted common parts reduce the remaining triangulation choice to the original triangle. This gives coverage and common-face intersections.

The three full lift simplices are exactly the minimizing cofaces. Their barycenters are interior; a face missing a vertex of every block is on the boundary, since its outer vertices lie on a proper outer face and an exposing functional can be extended independently over each proper block face. Thus \(e=2+2k\), and the three minimizers form one orbit. Use \(k=0\) for the original triangle.

Set the heights on the inner lifts to zero modulo affine functions; they form an affine basis. Write \(\epsilon_i\) for evaluation of the remaining height at \(a_i\). The restriction and scalar blocks at minimizer \(i\) are
\[
 R_i=\begin{pmatrix}\epsilon_i\\ \epsilon_{i+1}\end{pmatrix},
 \qquad B_i=A_k\epsilon_i+D_k\epsilon_{i+1}.
\]
For an explicit compatible polarization, at \(b_0\) use the transverse polygon with cyclic vertices \((0,0),(0,8),(-2,7),(-3,6)\). For \(k>0\), over this polygon take two dual simplex fibers scaled by the slacks of the facets with normals \(b_1-b_0,b_2-b_0\). The resulting simple polytope has the wedged transverse normal fan. Rotate this choice to the other minimizers. Integrating the fiber volumes along the two outer facets gives, with \(c_k=(2k+1)!((k+1)^k/k!)^2\),
\[
 A_k=c_k\int_0^8[u(9-u)]^k\,du,\qquad
 D_k=c_k\int_0^1[(1-v)(8-5v)]^k\,dv .
\]
In particular \((A_0,D_0)=(8,1)\) and \((A_1,D_1)=(2816,76)\). Both entries are positive for every \(k\), so the stacked \(B\) has determinant \(A_k^3+D_k^3>0\). **Both ranks are three:** there is no nonzero primitive restriction for the proposed test.

The direct Reynolds calculation resolves the failure. Let \(x_i\) be the outer vertex variables. For \(k\ge1\) they form a basis after linear reduction, and every pair of triangulation vertices is an edge. Hence there are no quadratic Stanley–Reisner relations. On the bases \((x_i^2)_i\) and \((x_ix_{i+1})_i\), Reynolds consists of two blocks \(J_3/3\), where \(J_3\) is all ones. For \(k=0\), elimination instead gives \(x_i^2=5p_i-p_{i-1}\), where \(p_i=x_ix_{i+1}\) form a basis. Reynolds is \(J_3/3\), of rank one. These are also genuine nonempty-box star tests if desired: freely join with the unsubdivided segment \([0,2]\) and take its height-one midpoint box point. Its reduced closed-star ring is the ring just computed.

**No fixed minimizer; strict rank test succeeds.** Freely join \(r\ge2\) copies of the \(k=0\) triangulation, with independent rotations and factor permutations. There are \(3^r\) minimizers in one orbit and \(e=2r\). The restriction matrix reads the two local coordinates in each factor, so its rank is \(3r\). For the sum polarization, each row of \(B\) is proportional, with the same nonzero factor, to the concatenation of the selected rows \(8\epsilon_i+\epsilon_{i+1}\) from the factors. Its image is the space of additive functions on \(\{0,1,2\}^r\), of dimension \(2r+1\). Thus the rank gap is exactly \(r-1\).

For \(r=2\) the Hodge-index certificate is explicit. Give the outer vertices height \(+1\) in the first factor and \(-1\) in the second. In one polygon factor, shifting both outer supports by \(s\) gives normalized area \(25+18s+3s^2\), so \(L^2=25,\ DL=9,\ D^2=3\). The opposite-sign class is primitive at every minimizer, and its square pairs with the product polarization squared to give \(2(3)(25)-4(9)^2=-174\) at each. The orbit sum is **\(-1566\)**.

The averaged-square approach therefore looks promising, but the strict rank inequality is not necessary, even for Picard-rank-two transverse fans in unbounded dimension. No local Reynolds zero was found to promote to a Definition 2.10 counterexample; Question 4.36 is not settled by these tests.
