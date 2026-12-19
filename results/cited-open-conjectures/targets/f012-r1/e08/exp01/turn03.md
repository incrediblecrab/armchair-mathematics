REPORT:

**The proposed \(C_{12}\) bound is false.** In dimension \(14\), degree \(8\), the traces in element-order sequence \((1,2,3,4,6,12)\) are
\[
(2913,713,81,9,-79,-3).
\]
Thus \(H_3+H_6+2H_{12}\) has coefficient \(81-79-6=-4\). The full character sum is \(3636\), giving trivial multiplicity \(303\), **not a counterexample to Question 4.36**. In the same family the degree-three coset sum is \(12-4k\), so the failure is unbounded even in a fixed degree.

**Construction.** Let \(A,B\) be copies of the triangle with cyclically ordered vertices \((1,0),(0,1),(-1,-1)\) in separate coordinate planes. Take the base
\[
P_0=[-1,1]\times\operatorname{conv}(A\cup B)
\]
in coordinates \((x,z,w)\), with affine lattice given by integral coordinates and \(\sum z_i+\sum w_i\equiv1\pmod3\). The generator acts by \((x,z,w)\mapsto(-x,Cz,Cw)\), where \(C(a,b)=(-b,a-b)\).

Let \(R_k\) be the free sum of \(2k\) hexagons in separate standard lattice planes, each with rim vertices \(D^i(1,0)\), \(0\le i<6\), where \(D(a,b)=(a-b,a)\). On each pair of planes the generator acts by \(J(v,w)=(w,Dv)\). Take \(P_k=P_0*R_k\), the lattice free join with independent homogenizing grades added. The displayed witness is \(k=2\).

**Triangulation certificate.** Write \(v_s=(s,v)\), and \(Z_s=\{v_s:v\in Z\}\). The complete base facet list is indexed as follows. For each \(s=\pm1\), take \(A_0\cup B_s\). For each \((Z,Y,a)=(A,B,s),(B,A,0)\) and each consecutive cyclic pair \(u,v\) of \(Z\), also take
\[
Y_a\cup\{u_0,v_0,v_s\},\qquad Y_a\cup\{u_0,u_s,v_s\}.
\]
The generator permutes these 26 simplices. Exact enumeration of all 2,964 signed affine circuits of the 18 vertices found no incompatible pair among the 325 simplex pairs. Their normalized volumes are \(24\times1+2\times3=30=\operatorname{Vol}(P_0)\). For \(R_k\), take the origin and one consecutive rim edge per plane. These unimodular simplices are permuted by \(J\). Joining every base simplex with every moving simplex gives, at \(k=2\), 33,696 facets of total normalized volume 38,880.

**Fixed-cone rank test.** For \(c=g^4\), the two maximal fixed cones have primitive rays
\[
(3s,1,0),\quad(0,1,0),\quad(0,0,1)\qquad(s=\pm1)
\]
in coordinates \((x,b/3,r)\), where \(b,r\) are the join grades. Their heights are \(3,3,1\). Raising the ray monomials to degree three gives absolute determinant \(9\) on both cones. But the only height-one monomial is on the last ray and is \(K=\langle g^3\rangle\)-trivial. The unmatched direction is the sign representation on \(x\); the mixed parameter rank is therefore **2 rather than 3 on both cones**.

**Exact traces.** Definition 2.10 gives \(H_o(P_k)=F_oE_o^k\), with \(f=1+12t+12t^2+5t^3\) and \(a=(1+t)(1+t+t^2)\):

| Order \(o\) | Base \(F_o\) | Moving factor \(E_o\) |
|---:|---|---|
| 1 | \(f\) | \((1+4t+t^2)^2\) |
| 2 | \(f\) | \((1+t)^4\) |
| 3 | \(1+5t^3\) | \((1+t+t^2)^2\) |
| 4 | \(a\) | \((1+t^2)^2\) |
| 6 | \(1+5t^3\) | \((1-t+t^2)^2\) |
| 12 | \(a\) | \(1-t^2+t^4\) |

For the base count the triangle gauge is \(q(i,j)=\max(i+j,-2i+j,i-2j)\). At grade \(b\), count fixed points with \(|x|\le b\), \(q(z)+q(w)\le b\), and \(\sum z_i+\sum w_i\equiv b\pmod3\). For the moving count, a hexagon has \(6n\) points of gauge \(n>0\), gauges add in the free sum, and every nonidentity power of \(J\) fixes only the origin. Direct fixed-point enumeration in the independent join grades, followed by determinant multiplication, independently reproduced all six witness traces.

The base and single moving factor have trivial-multiplicity sequences \((1,3,3,3)\) and \((1,1,3,1,1)\). Their graded tensor product therefore has an invariant in every degree \(0,\ldots,3+4k\). **The entire family rules out the coset bound, but no member refutes Question 4.36.**
