REPORT:

**No counterexample.** For \(G=\mathrm{UT}_3(\mathbb F_3)\) and \(N=3\), both proposed transportation polytopes have effective \(h^*_3\) in every degree. The computation also excludes **every** positive integral capacity choice \(c=(A,B,A+B)\), \(s=A+B\), at this \(N\). This family therefore supports the effectiveness statement but does not settle it in general.

Put \(q=t^{1/3}\). The trace vectors below are ordered as identity, nonidentity center, row-fixing shear, row rotation (populations \(1,2,6,18\)). Multiplicity vectors are ordered as the trivial character, each \(\chi_{h,0}\) with \(h\ne0\), each \(\chi_{h,j}\) with \(j\ne0\), and each of the two degree-three irreducibles, where \(\chi_{h,j}(g_{abc})=\omega^{ha+jb}\).

| Exact result | \(s=2,\ c=(1,1,2)\) | \(s=3,\ c=(1,2,3)\) |
|---|---:|---:|
| Fixed counts \(F(1)\) | \((15184,10,10,64)\) | \((319032,18,66,216)\) |
| Fixed counts \(F(4)\) | \((28153745425,325,27091,15625)\) | \((2552926297965,825,227481,91125)\) |
| Coefficient traces \(T(4)\) | \((28153487297,335,27041,15497)\) | \((2552920874421,843,227151,90693)\) |
| Multiplicities at \(q^4\) | \((1042738117,1042722620,1042718772,3128165218)\) | \((94552735981,94552645288,94552599802,283657874842)\) |
| Multiplicities at \(q^{49}\) | \((1,0,0,0)\) | \((51,24,30,92)\) |
| Negative / zero / positive multiplicities, \(4\le k\le50\) | \(0/21/496\) | \(0/11/506\) |

**Why the scan is conclusive.** The affine dimension is \(16\), so Proposition 2.28 bounds the \(q\)-degree by \(3\cdot17-1=50\); the actual degree is \(49\) in both cases. Degrees \(0\) through \(3\) are effective by Example 2.29. For the remaining degrees I used direct integer fixed counts, with an independent count in the original array coordinates at heights \(1,2,4\). The determinant on the four types is
\[
D_g(z)=(1-z)^{17-2p_g}(1+z+z^2)^{p_g},\qquad p_g=(0,6,4,5).
\]
Thus \(T_g(k)=[q^k]D_g(q^3)\sum_m F_g(m)q^m\). In particular, the \(q^4\) row subtracts \((17,-1,5,2)\) times \(F(1)\) componentwise before character decomposition.

**Why the capacity-family exclusion is not just sampling.** By symmetry take \(A\ge B>0\). In the three-node flow description, feasibility of a vertex tree changes only on a cut equality \(iA+jB=0\) with \(|i|,|j|\le3\). The resulting sectors have successive primitive rays \((1,0),(3,1),(2,1),(3,2),(1,1)\). Within each sector the flow polytope is a Minkowski sum of the two ray polytopes with their ray-coordinate weights; averaging over \(\langle g\rangle\) gives the same identity for fixed loci. Multivariate Ehrhart counting therefore makes each multiplicity polynomial of total degree at most \(16\) on each ray-coordinate residue class modulo \(3\). Across all sectors, residues, degrees \(0\le k\le50\), and four irrep types, the binomial-basis expansion had **0 negative, 103,107 zero, and 1,020,525 positive coefficients**. That certifies nonnegativity at every positive integral parameter.

The same test excluded all positive dilations of 37 additional primitive rays with \(1\le c_0\le c_1\le c_2\le s\le6\), \(\sum c_i\ge2s\), outside the rectangle family above: their univariate residue-class expansions had **0 negative, 7,488 zero, and 377,460 positive coefficients**.
