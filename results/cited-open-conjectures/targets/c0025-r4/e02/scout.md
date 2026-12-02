**No counterexample established.** Wall’s unitary class formulas give one exact result: for \(\mathrm{PSU}_4(2)\) on unordered orthogonal decompositions into nonsingular lines, \(\delta=31/80>89/325\). That rules out \(d=4\) in the third hypothesis, but does not settle the other parameters or the universal bound.

**\(F_4(2)\): fix the embedding before using the character tables.** Carter’s *Finite Groups of Lie Type* (1985) supplies the subsystem construction: in the usual coordinates for \(F_4\), take the root subgroups for \(\pm e_i\) and \(\pm e_i\pm e_j\). These specify the standard \(B_4\), rather than just an abstract copy of \(\mathrm{Sp}_8(2)\). The 1985 *ATLAS of Finite Groups* is a source for class data; I do not recall a verified fusion for this particular embedding. Given that fusion, the exact test is
\[
(1_H^G)(g)=|C_G(g)|\sum_{[h]_H\mapsto[g]_G}\frac1{|C_H(h)|},
\qquad
\delta(G)=\sum_{[g]_G:\,(1_H^G)(g)=0}\frac1{|C_G(g)|}.
\]
The identity value must be \(69{,}888\), but that alone does not distinguish candidate fusions. The \(S_3\) quotient counts Weyl-group types, not elements of \(F_4(2)\): distinct rational tori can share nonregular elements, and a torus count omits nonsemisimple elements.

**\(\Omega_7(3)\) and \(\Omega_9(3)\): only the length-one blocks carry the fixed-line norm information.** The relevant source is G. E. Wall, *On the conjugacy classes in the unitary, symplectic and orthogonal groups* (1963). For \(\epsilon=\pm1\), put \(E=\ker(g-\epsilon I)\). Since \(g\) is an isometry, \(E^\perp=\operatorname{im}(g-\epsilon I)\). Thus every \(\epsilon\)-Jordan block of length greater than one contributes its eigenvector to the radical of \(E\); the form on \(E/\operatorname{rad}E\) is the multiplicity-space form for the length-one blocks. This gives a class-data test without constructing either coset action. Crucially, if that quotient has dimension one, retain its **square class**, not just its dimension. After the spinor-norm filter, the test is constant on a whole \(SO\)-class even if the class splits in \(\Omega\).

**Unitary frames: an exact small-parameter check.** Write \(U\) for the full unitary isometry group. Applying Wall’s classification in dimension four gives the following complete list of \(U_4(2)\)-classes in \(SU_4(2)\) missed by the frame stabilizer:

| Eigenvalue or Jordan data | Number of classes | \(\lvert C_U(g)\rvert\) per class |
|---|---:|---:|
| Four primitive fifth roots | 1 | 15 |
| \(J_3(1)\oplus[1]\) | 1 | 144 |
| \(J_3(a)\oplus[1]\), \(a\in\mathbb F_4^\times\setminus\{1\}\) | 2 | 36 |

To see completeness, organize eigenvalues into orbits under \(x\mapsto x^{-2}\). There is no orbit of length two. A length-three orbit consists of the roots of \(t^3-w\) for a nontrivial \(w\in\mathbb F_4^\times\), so a labelled monomial 3-cycle realizes it. For a length-four orbit the determinant is \(x^{1-2+4-8}=x^{-5}\); determinant one therefore forces order five, which the frame stabilizer lacks. For eigenvalues in \(\mathbb F_4^\times\), blocks of sizes \(1,2,4\) are realized by cycles of those lengths, whereas a size-three Jordan block cannot occur in a monomial matrix in characteristic two. Its remaining eigenvalue must be \(1\) by the determinant condition.

The full frame stabilizer realizes all three determinants, so \(SU\) is transitive on the same frames as \(U\). Each omitted full \(U\)-class therefore contributes \(3/|C_U(g)|\) to the derangement proportion in \(SU\), giving
\[
\delta=3\left(\frac1{15}+\frac1{144}+\frac2{36}\right)=\frac{31}{80}.
\]
This provides a check on both deduplication and determinant normalization for a calculation in dimensions \(5\) through \(10\).
