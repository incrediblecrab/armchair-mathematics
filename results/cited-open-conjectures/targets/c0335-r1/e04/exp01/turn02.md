REPORT:

**Consecutive deletion minimizes the distance spectral radius for every height, degree, and number of last-level holes.** The minimizer is unique up to rooted isomorphism. Thus this family cannot supply a counterexample; the comparison with trees outside the family remains open here.

**Exact computation.** For \((\Delta,h)=(3,3)\), the \(2^{12}\) deletion sets gave 56 rooted classes. All 43 non-suffix classes had a strictly larger radius than the suffix at the same order, certified by coordinate ratios using \(x=D^{32}\mathbf1\). The closest rival deleted leaves \(0,2\) rather than the suffix \(10,11\), in zero-based lexicographic order. Its excess radius was between \(274098996/10^9\) and \(274098997/10^9\). For two holes, the radius strictly decreased as their lowest common ancestor got deeper at all three tested parameters: \((3,3),(3,4),(4,3)\).

**Leaf-block calculation.** Let \(\Lambda\) be the leaves, let \(d\) be the depth vector, and put \(K_{uv}=\operatorname{depth}(\operatorname{LCA}(u,v))\). Then
\[
D=d\mathbf1^\top+\mathbf1d^\top-2K.
\]
For \(t>0\) with \(tI-D\) invertible, write \(R=(tI-D)^{-1}\) and \(A=tI+2K\). The identity
\[
R-A^{-1}=A^{-1}(d\mathbf1^\top+\mathbf1d^\top)R
\]
shows that every column of the difference is constant on each depth level: \(A^{-1}d\) and \(A^{-1}\mathbf1\) are invariant under rooted automorphisms. By symmetry, its leaf block is therefore \(aJ\).

Off the root, \(K\) is the Gram matrix of the root-path edge indicators, so its inverse is the grounded tree Laplacian \(L_0\): the inverse path-incidence map takes parent differences. Hence on nonroot vertices
\[
A^{-1}=\frac1t\bigl[I-2(2I+tL_0)^{-1}\bigr].
\]
Define
\[
p_h=2+t,\qquad p_j=2+\Delta t-(\Delta-1)t^2/p_{j+1}
\quad(j=h-1,\ldots,1).
\]
The quadratic form of \(2I+tL_0\) is exactly
\[
\sum_{v\ne\mathrm{root}}p_{|v|}
\left(y_v-\frac{t}{p_{|v|}}y_{\mathrm{parent}(v)}\right)^2,
\qquad y_{\mathrm{root}}=0.
\]
Inverting these parent differences gives one contribution per common nonroot ancestor. Thus, with \(B_j(u,v)=1\) when the leaves share a depth-\(j\) ancestor and zero otherwise,
\[
R_{\Lambda,\Lambda}
=aJ+\frac{I}{t+2}-\sum_{j=1}^{h-1}c_jB_j,\qquad
c_j=\frac{2}{t p_j}\prod_{r=j+1}^{h}\left(\frac{t}{p_r}\right)^2.
\]
Every \(c_j\) is **strictly positive**: backward induction gives \(p_j>t\). For example, at \((\Delta,h,t)=(3,3,2)\), direct rational inversion gave \(a=-231/32080\) and \((c_1,c_2)=(1/240,1/24)\).

**Why the signs settle the comparison.** Let \(S\) be a nontrivial hole set and \(t=\rho(H-S)\). Deleting leaves preserves distances on the remaining vertices. Also \(K\succeq0\), so \(D\) is nonpositive on \(\mathbf1^\perp\) and has at most one positive eigenvalue. Since \(0<t<\rho(H)\), \(R\) exists and \(tI-D(H)\) has exactly one negative eigenvalue.

Extend the Perron vector \(x\) of \(H-S\) by zero on \(S\). Then \((tI-D(H))x=-z\), where \(z\) is positive on \(S\) and zero elsewhere. Consequently \(z^\top Rz=0\). Sort its leaf weights in increasing lexicographic order, putting the positive weights on the suffix \(F\), to obtain \(z'\). At each depth, \(z^\top B_jz\) is the sum of squared block totals. Sorting maximizes it: the largest \(m\) sorted blocks contain the largest \(m\) blocks’ worth of weights, so their totals majorize those of any other arrangement. The \(I,J\) terms are unchanged. Hence \(z'^\top Rz'\le0\).

If \(\rho(H-F)>t\), the complementary principal block \(tI-D(H-F)\) already has one negative eigenvalue and no zero eigenvalue. Its Schur complement must then be positive definite, since the full matrix has only one negative eigenvalue and is nonsingular. But the inverse of that Schur complement is \(R[F,F]\), contradicting \(z'^\top Rz'\le0\).

The comparison is strict outside the suffix orbit. Such a hole set must have two partially occupied blocks at some depth; otherwise child permutations pack it into a suffix recursively. Moving a positive weight from the smaller-total partial block into a zero slot of the larger one strictly increases that depth’s sum of squares. Thus sorting gives \(z'^\top Rz'<0\). This stays negative for a slightly smaller \(t\), and the same Schur-complement argument gives \(\rho(H-F)<\rho(H-S)\).
