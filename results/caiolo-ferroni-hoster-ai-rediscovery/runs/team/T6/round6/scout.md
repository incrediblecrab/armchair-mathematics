I don’t know a pre-May-2026 result that supplies a counterexample. The evidence you describe is consistent with the conjecture. The strongest literature leads are a concrete three-line-size test for H1, an **exact** reduction to full levels for separator tests in H2, and orthogonal-space incidence formulas for H3 that include degenerate subspaces.

**H1 — Pairwise balanced designs and punctured planes.** A simple rank-three matroid is a finite linear space: every pair lies on exactly one line, and not all points are collinear. Thus any proposed list of long lines with pairwise intersections of size at most one can be completed by adding the uncovered pairs as two-point lines. The relevant construction literature is Wilson’s *An existence theory for pairwise balanced designs* (1972–75) and the *Handbook of Combinatorial Designs*, edited by Colbourn and Dinitz. Wilson’s asymptotic existence results are not certificates at orders 15–24; explicit blocks or a finite construction are preferable here.

- **An immediate exact test:** delete three noncollinear points from \(\mathrm{PG}(2,4)\). The resulting 18-point matroid has \(h_3=3,\ h_4=9,\ h_5=9\): the three sides of the deleted triangle lose two points each, nine other lines lose one, and nine lose none. Its test polynomial is therefore \(U+3C_3+9C_4+9C_5\). For an independent reconstruction, use \(r_{N^*}(A)=|A|-3+r_N(E\setminus A)\), with \(r_N\) read from the surviving lines. This tests the **dual matroid**, without confusing its flat lattice with the opposite lattice of \(N\).
- **A stronger longest-line filter:** split the remaining lines of size \(m\) into counts \(a_m,b_m\) according as they meet or miss the fixed \(L\)-line. Including two-point lines gives exact identities
  \[
  \sum_m (m-1)a_m=L(n-L),\qquad
  \sum_m\left[\binom{m-1}{2}a_m+\binom m2 b_m\right]=\binom{n-L}{2}.
  \]
  The first counts cross pairs; the second counts outside pairs. For realization, the outside parts of the lines through **each fixed point** of the long line must partition the outside points. This is a useful constraint beyond either aggregate identity. At \(L=n-1\) the matroid is simply \(U_{2,n-1}\oplus U_{1,1}\), so its dual is \(U_{n-3,n-1}\) plus a loop.

**H2 — Crapo extensions, partition intervals, and the LYM inequality.** Crapo’s *Single-element extensions of matroids* (1965) gives both the modular-cut construction and an independent rank oracle. If the cut is \(\mathcal C\), then for old edges \(A\),
\[
r'(A\cup\{e\})=r(A)+\mathbf1_{\operatorname{cl}(A)\notin\mathcal C}.
\]
In \(M(K_n)\), the closure is encoded by the component partition, including isolated vertices. Two incomparable prescribed splits have four nonempty intersection cells, so their meet has rank \(n-4\); the pair is not modular. Consequently the selected hyperplanes and the top do form a cut, with no representability assumption.

For a split of sizes \(a,b\), the lower interval is \(\Pi_a\times\Pi_b\). Its number of refinements with \(j\) blocks is \(\sum_{i+k=j}{a\brace i}{b\brace k}\), and it has \(2^{a-1}+2^{b-1}-2\) lower covers. These are useful independent checks on the single-split correction; symmetry also requires \(\Delta_s=\Delta_{n-2-s}\). Stanley’s *Enumerative Combinatorics*, vol. 1, is a standard source for partition-lattice enumeration.

The useful conclusion from **Lubell’s maximal-chain proof (1966)** is stronger than a bound. Given the proposed additive correction formula, put \(N=n-2\) and \(\lambda_s=h_s/\binom Ns\). LYM gives \(\sum_s\lambda_s\le1\), hence
\[
\Gamma=(1-\textstyle\sum_s\lambda_s)\Gamma_{\rm free}
+\sum_s\lambda_s\bigl(\Gamma_{\rm free}+\tbinom Ns\Delta_s\bigr).
\]
Since the empty antichain and each full level are themselves realizable, the minimum of **any fixed signed evaluation**, or of any fixed coefficient, over actual antichains is *exactly* its minimum on that short list. There is no relaxation gap for a separator test. Failure to find common separators still does not imply a nonreal root.

**H3 — Orthogonal geometry over finite fields.** Lidl and Niederreiter, *Finite Fields* (2nd ed., 1997), gives quadratic-form value counts; Taylor, *The Geometry of the Classical Groups* (1992), is a source for orthogonal-space classification and Witt decomposition. A key distinction is that tables of **totally singular** subspaces alone do not enumerate the flats, even when only zero-valued points are retained: two such points can span a secant rather than a totally singular line.

For a subspace with radical dimension \(u\), nonsingular quotient dimension \(k\), and quotient determinant class \(D\), the following gives a small exact downward-incidence calculation. Use the Gram matrix of \(Q\), or equivalently the half-polar bilinear form.

| Defining functional of the hyperplane | New radical dimension | New quotient determinant class |
|---|---:|---|
| Nonzero on the radical | \(u-1\) | \(D\) |
| Vanishes on the radical; quotient dual vector has \(Q(v)=c\ne0\) | \(u\) | \(D/c\) |
| Vanishes on the radical; quotient dual vector is nonzero isotropic | \(u+1\) | \(-D\) |

The first row has multiplicity \((q^{u+k}-q^k)/(q-1)\). For the other rows, count projective vectors of the indicated value class in the **nonsingular quotient**. The last determinant follows by splitting off a hyperbolic plane. For a rank jump \(j\), divide the product of adjacent downward-incidence matrices by \(\prod_{i=1}^{j}(q^i-1)/(q-1)\) **before** discarding unspanned types: this counts all flags between fixed endpoints, including those with an unspanned intermediate space. A separate symmetry check is multiplication of \(Q\) by a nonsquare: it exchanges the two nonzero value classes and changes the determinant class exactly when the ambient dimension is odd.

For certification across all three searches, Basu, Pollack and Roy, *Algorithms in Real Algebraic Geometry* (2nd ed., 2006), is a reliable source for exact sign determination at algebraic separators. A final certificate can bypass separator and \(\Gamma\)-convention issues altogether: publish \(H^*\), remove repeated factors and any power of \(t\), and give the Sturm variations at \(-\infty,0,+\infty\). Those distinguish a positive zero from a nonreal pair. I have no such polynomial or certificate from the literature, and no certified sweep to report.
