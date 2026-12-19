> **Question 4.36.** Does Conjecture 1.3 hold if we further assume that \(P\) admits a \(G\)-invariant lattice triangulation?

- **Conjecture 1.3.** “[Sta11a, Conjecture 12.4] Assume that \(h^*(P,\rho;t)\) is a polynomial, and let \(h^*(P,\rho;t)_m\) in \(R(G)\) denote the coefficient of \(t^m\) for any nonnegative integer \(m\). If \(h^*(P,\rho;t)_m\) is nonzero and effective, then the trivial representation occurs with nonzero multiplicity in \(h^*(P,\rho;t)_m\).”

- **Lattice, polytope, and action.** “A lattice \(M\) is a free abelian group of finite rank. We write \(M_k:=M\otimes_{\mathbb Z}k\) for a field \(k\).” “Let \(M\) be a lattice and let \(Q\subset M_{\mathbb R}\) be a rational polytope i.e. the convex hull of finitely many points in \(M_{\mathbb Q}\). Then \(Q\) is a lattice polytope if its vertices lie in \(M\).” “An affine representation of \(G\) acting on \(M\) is a group homomorphism \(\rho:G\to\operatorname{Aff}(M)\).” “Let \(M\cong\mathbb Z^d\) be a lattice of rank \(d\). Let \(G\) be a finite group with identity element \(\mathrm{id}\) and let \(\rho:G\to\operatorname{Aff}(M)\) be an affine representation of \(G\). Let \(P\subset M_{\mathbb R}\) be a \(G\)-invariant \(d\)-dimensional lattice polytope.”

- **\(G\)-invariant lattice triangulation (§3.1).** “A polytopal complex \(S=\{F_i\}_{i\in I}\) in \(M_{\mathbb R}\) is a collection of polytopes \(F_i\) in \(M_{\mathbb R}\) indexed by a finite subset \(I\) such that:
  
  (1) Every (possibly empty) face of \(F_i\) lies in \(S\) for all \(i\in I\).
  
  (2) The intersection \(F_i\cap F_j\) is a (possibly empty) face of both \(F_i\) and \(F_j\) for all \(i,j\in I\).”
  
  “We say that \(S\) is \(G\)-invariant if \(g\cdot F\in S\) for all \(g\) in \(G\) and \(F\in S\). Elements of \(S\) are called faces of \(S\), and the \(0\)-dimensional and maximal faces of \(S\) are called vertices and facets respectively. We say that \(S\) is a lattice or rational polytopal complex if the vertices of \(S\) lie in \(M\) or \(M_{\mathbb Q}\) respectively. The support \(\operatorname{Supp}(S)\) of \(S\) is the union of the faces \(\{F_i:i\in I\}\) in \(M_{\mathbb R}\). We say that \(S\) is a polyhedral subdivision of its support. In particular, a polyhedral subdivision of \(P\) is a polytopal complex in \(M_{\mathbb R}\) with support \(P\). A triangulation of \(P\) is a polyhedral subdivision of \(P\) such that each facet is a simplex i.e. has precisely \(d+1\) vertices.”

- **Representation ring, effectiveness, and trivial representation.** “Let \(R(G)\) be the complex representation ring of \(G\) (see Section 2.3). Then \(R(G)\) is the free \(\mathbb Z\)-module with basis given by the classes \([V]\) in \(R(G)\), as \(V\) varies over all irreducible finite-dimensional \(\mathbb CG\)-modules, and an element of \(R(G)\) with nonnegative integer coefficients with respect to this basis is called effective. We say that a power series in \(R(G)[[t]]\) is effective if all its coefficients are effective.” “The trivial representation \(\mathbf 1\) is the vector space \(\mathbb C\) with \(G\) acting trivially.”

- **Lattice-point representations.** “Given a positive integer \(m\), let \(L(P,\rho;m)\) in \(R(G)\) be the class of the permutation representation of \(G\) acting on \(P\cap\frac1m M\).” “By Example 2.11, \(L(P,\rho;0)=1\in R(G)\)”

- **Extended lattice and determinant.** “Above, we let \(\widetilde M=M\oplus\mathbb Z\) and consider \(\operatorname{Aff}(M)\) as the subgroup of \(\operatorname{GL}(\widetilde M)\) consisting of linear transformations that preserve projection onto the last coordinate \(\operatorname{pr}:\widetilde M\to\mathbb Z\). In particular, we consider \(\widetilde M_{\mathbb C}\) as a \(\mathbb C[G]\)-module. If \(V\) is a finite-dimensional \(\mathbb C[G]\)-module, we write \(\det(I-Vt):=\sum_i(-1)^i[\bigwedge^i V]t^i\in R(G)[t]\) (see (2)).”

- **Definition 2.10.** “The equivariant Ehrhart series is the power series
  \[
  \operatorname{Ehr}(P,\rho;t):=\sum_{m\geq0}L(P,\rho;m)t^m\in R(G)[[t]].
  \]
  The equivariant \(h^*\)-series is the power series
  \[
  h^*(P,\rho;t):=\det(I-\widetilde M_{\mathbb C}t)\operatorname{Ehr}(P,\rho;t)\in R(G)[[t]].
  \]
  When \(h^*(P,\rho;t)\) is a polynomial we also call it the equivariant \(h^*\)-polynomial.”
