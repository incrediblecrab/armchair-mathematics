REPORT:

**The proposed inequality is false in the central-vertex case.** I obtained an invariant lattice triangulation in dimension \(13\) with \([t^3](H_4+2H_{12})=[t^9](H_4+2H_{12})=-6\). It is **not** a counterexample to Question 4.36: the full group averages in those degrees are positive.

| Degree | \(H_1\) | \(H_2\) | \(H_3\) | \(H_4\) | \(H_6\) | \(H_{12}\) | Group sum | Trivial multiplicity |
|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| 3 | 2,035,472 | 2,128 | 65 | 0 | 1 | −3 | 2,037,720 | 169,810 |
| 9 | 11,428,748 | 3,436 | 65 | 0 | 1 | −3 | 11,432,304 | 952,692 |

**Construction.** Let \(U(x,y)=(x-y,x)\), \(r_i=U^i(1,0)\), and \(B=\operatorname{conv}\{r_0,\ldots,r_5\}\). Let \(Q=\operatorname{conv}\{\pm e_1,\pm e_2,\pm e_3\}\) in the affine lattice \(\{z\in\mathbb Z^3:\sum z_j\equiv1\bmod2\}\). Let \(R_k\) be the convex hull of \(2k\) copies of \(B\) in separate coordinate planes in \(\mathbb Z^{4k}\). Set
\[
P_k=B\times Q\times R_k.
\]
Use the product affine lattice, or translate by \(-(0,e_1,0)\) to obtain an ordinary lattice. Let \(g\) act by \(U^2\) on \(B\), negation on \(Q\), and \((x,y)\mapsto(y,Ux)\) on each pair of planes of \(R_k\). Then \(P_k^{g^3}=B\times0\times0\) and \(P_k^G=\{0\}\). The table uses \(k=2\).

**Triangulation certificate.** Triangulate \(B\) by the six sectors \(0,r_i,r_{i+1}\), with indices modulo six. Color the center, even rim and odd rim by \(0,1,2\), respectively. On each sector times \(Q\), take the lower facets from the following heights, with rows indexed by color and columns by axis, independent of sign:
\[
\begin{pmatrix}0&1&2\\4&0&8\\16&32&0\end{pmatrix}.
\]
Exact lower-facet enumeration gives 31 simplices per sector. Across the six sectors the normalized-volume histogram is \(144\) of volume \(1\), \(36\) of volume \(2\), and \(6\) of volume \(4\), totaling \(240\). The lifts agree on shared faces. In particular, the three diagonal antipodal pairs form one lower simplex in each sector. Its \(a=g^3\) slice is the whole sector, with all three orbit-sum rays of height **two**; the central vertex is the midpoint of the color-zero antipodal pair.

For an explicit indexing of the product simplices, order each base simplex by \(s(1+3i+j)\) for color \(i\), zero-based axis \(j\), and sign \(s\). Label the moving planes \(-k,\ldots,-1,1,\ldots,k\), pairing opposite labels. A moving simplex consists of the origin and one consecutive rim edge per plane. Order the planes by label, place the origin between the negative and positive labels, and order each edge forwards for negative labels and backwards for positive labels. Take all monotone staircase paths in each pair of ordered simplices. These orders agree on common faces, and \(g\) reverses both orders, so it preserves the triangulation. The moving simplices are unimodular. At \(k=2\) this gives \(310{,}239{,}072\) maximal simplices of total normalized volume \(\binom{13}{5}240\cdot6^4=400{,}308{,}480\), the product volume.

**Exact sector calculation.** In fixed coordinates \((x,y,m)\) the lattice requires \(m\) even. The sector rays are \((0,0,2),(2r_i,2),(2r_{i+1},2)\). Opening facets by displacement \((1,2,1009)\), the box enumerators in the two \(b\)-triples are
\[
(A,A,D),\quad(C,A,A),\qquad
A=3t^2+t^4,\quad D=t^2+3t^4,\quad C=1+3t^2.
\]
Their sum is \(1+16t^2+7t^4\). Using the actual denominator \((1-t^2)^3\) in Definition 2.10, and \(1/(1-t^2)\) for the \(G\)-fixed point, gives
\[
H_4=(1+16t^2+7t^4)(1+t^2)^{2k},\qquad
H_{12}=(1+t+t^2)(1+t)^2(1-t^2+t^4)^k.
\]
Thus \([t^3](H_4+2H_{12})=6(1-k)\): the failure is unbounded, not a single small negative coefficient. For the other traces, the identity counts use \(L_B(m)=3m^2+3m+1\), \(L_Q(m)=(m+1)(2m^2+4m+3)/3\), and \(\operatorname{Ehr}(R_k;t)=(1+4t+t^2)^{2k}/(1-t)^{4k+1}\). Every nonidentity power fixes only the origin on \(R_k\). Multiplying the fixed counts by the corresponding determinants gave positive trivial multiplicity in **every supported degree** for \(1\le k\le6\).

The **central-triangle** argument survives. Choose the displacement inside that triangle so its box is closed on the lower ends. The \(a\)-fixed box is a graded \(b\)-permutation set, and its \(b\)-fixed subset is exactly the generator-fixed box: fixing by \(b\) equates the coefficients on the three cycled orbit sums. The quotient by the carrier span has no \(a\)-fixed directions. Tensoring the box permutation module with the stated graded exterior algebra therefore makes the pooled central contribution three times a graded \(C_3\)-invariant dimension. The exterior half-open triangles contribute only to \(H_4\), with nonnegative box enumerators and quotient determinant factors \(1+t\) and \(1+t^2\). It is the central **vertex**, not the central triangle, that rules out this pooling bound as a route to Question 4.36.
