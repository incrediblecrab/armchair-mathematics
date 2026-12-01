I don’t know a pre-May-2026 counterexample or a theorem that settles these families. **H3 gives the smallest conclusive search: 13 mask orbits and three group parameters suffice to test the family for every \(m\ge2\).** H1 offers a different payoff: a common-sign certificate can cover infinitely many independently varying line sizes at once. The references below are from memory; the reductions are applications of those works, not results I attribute to them about the dual Chow polynomial.

**H1 — Truncated sums of lines.** These are *laminar matroids* in the sense of Fife and Oxley, *Laminar matroids* (2017): the disjoint blocks have capacity two, and their union has capacity \(r\). Below rank \(r\), the flats are exactly the tuples of line flats of the specified total rank. In particular, the all-twos base case is \(U_{r,2k}\), whose proper-flat flags can be checked just by counting nested subsets.

Ehrenborg’s *On posets and Hopf algebras* (1996) gives a useful independent route through flag enumeration and Cartesian products. For a flag of proper ranks \(s_1<\cdots<s_d<r\), encode one line by
\[
 A+mB=\sum_{0\le q_1\le\cdots\le q_d\le2}
 m^{\mathbf1\{\text{some }q_i=1\}}\prod_{\ell=1}^d z_\ell^{q_\ell}.
\]
A run at rank one chooses **one** atom, regardless of its length. The flag count is therefore \([z_1^{s_1}\cdots z_d^{s_d}]\prod_i(A+m_iB)\). More usefully, the corresponding flag-count contribution to the mixed difference \(C_j\) is the same coefficient of **\(B^j(A+2B)^{k-j}\)**. Applying the paper’s linear flag formula gives \(C_j\) directly, without subtracting large evaluations. There is no \(\binom{k}{j}\) here: the difference is for a *fixed* set of \(j\) lines.

For an exclusion certificate, the common-interlacing criterion used by Marcus, Spielman and Srivastava in *Interlacing Families I* (2015) is relevant. The direct sign version also handles degree drops: if \(e\) bounds all degrees, find \(e+1\) ordered nonpositive rational points where \(C_0\) alternates strictly and every \(C_j\) has the corresponding weak signs. The shifted multi-affine expansion then gives the strict signs for every size vector. Individual real-rootedness of the \(C_j\) is not enough.

**H2 — Binary quadratic level sets.** Taylor’s *The Geometry of the Classical Groups* (1992) and Lidl and Niederreiter’s *Finite Fields* (2nd ed., 1997) supply the quadratic-space classification and level counts. The important implementation distinction is between the radical \(R\) of the **polar bilinear form** on a subspace \(S\) and the part of \(R\) on which \(Q\) vanishes. If \(Q|_R=0\), retain the Arf type of \(S/R\); if \(Q|_R\ne0\), no Arf sign of a chosen complement is needed. Intrinsic type suffices for **downward** incidence counts: an isometry of two restricted spaces bijects their hyperplanes, irrespective of how either space sits in the ambient matroid.

There is an exact flat test that needs no column enumeration. Write \(\dim S=2s+b\), \(\dim R=b\), and count zero when computing \(N_0(S)=|\{v\in S:Q(v)=0\}|\). Then
\[
 N_c(S)=
 \begin{cases}
 (2^{2s+b}+(-1)^c\epsilon\,2^{s+b})/2,&Q|_R=0,\\
 2^{2s+b-1},&Q|_R\ne0,
 \end{cases}
\]
where \(\epsilon=+1\) for split quotient type and \(-1\) for nonsplit. The level-\(c\) columns span \(S\) **iff \(N_c(H)<N_c(S)\) for every hyperplane \(H<S\)**: failure means one hyperplane contains the entire level set. Removing zero changes neither comparison. Thus the same hyperplane-type table supplies both the downward walks and the endpoint test. Before filtering endpoints, the codimension-\(d\) multiplicities should sum to the Gaussian binomial \({\dim S\brack d}_2\); this checks the walk normalization independently of the Chow recursion.

**H3 — Dihedral gains on \(K_{4,4}\).** The direct references are Zaslavsky, *Biased graphs. I. Bias, balance, and gains* (1989) and *II. The three matroids* (1991). Use the **frame** rank \(r(X)=8-b(X)\), with \(b(X)\) the number of balanced components, isolates included—not the lift-matroid rank. Switching gains to identity on a spanning forest leaves only the nonforest edges to check for balance. Dowling’s *A class of geometric lattices based on finite groups* (1973) gives a second description: these are restrictions of rank-eight Dowling geometries, not the full geometries to which the usual Dowling-lattice formulas apply.

The parameter bounds can be certified before computing any polynomials. A simple cycle uses at most six nonidentity labels, since each is incident with one of three interior row vertices and the cycle uses at most two edges there. A reduced even word is consequently \((ab)^j\) with \(|j|\le3\); an odd word is a reflection. Hence all \(m\ge4\) give identical balanced cycles. Simultaneous \(S_3\) permutations and transposition preserve the matroid—the labels are involutions. Burnside’s count on the six off-diagonal bits gives \((64+3\cdot8+2\cdot4+8+3\cdot16+2\cdot2)/12=13\) orbits. Every mask has rank eight because a diagonal \(a\)-edge completes an unbalanced square through row and column zero.

For a genuine cubic \(G\), a negative integer discriminant would certify a counterexample once the mask, \(m\), and exact \(H^*\) are supplied: no real \(x\ne-1\) maps to a nonreal value of \(x/(1+x)^2\). I have no such discriminant or other exact witness from memory. These reductions leave the conjecture open; they are not evidence that any of the proposed families fails.
