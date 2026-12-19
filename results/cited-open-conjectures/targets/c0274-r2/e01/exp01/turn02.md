REPORT:

**No counterexample at the specified unequal weights.** At \(b=(2,3,5,7,11,13,17,19,23)\), the two non-Pappus liftings have exactly the same Jacobi ratio \(J=\det V[U,U]/\det V\), and it equals the flat product (1) over \(\mathbb Q\), not just modulo a prime. The labeled unbounded sets differ by eight topes in symmetric difference, so the equality was not a comparison of identical index sets.

Here are the common exact values in factored form. Write \(S=\{1,\ldots,9\}\), \(D_A=1-(\prod_{i\in A}b_i)^2\), and \(D_i=D_{\{i\}}\). Let \(\mathcal L=\{123,157,168,247,269,348,359,456\}\) denote the eight retained triples, and put \(K=D_S^{13}\prod_{T\in\mathcal L}D_{S\setminus T}\). For **each** dual lexicographic extension signature, \((1,2,3,4,5,6,7,8,9)\) and \((-7,8,-9,1,2,3,4,5,6)\), the results were
\[
\det V=\prod_{i=1}^{6}D_i^{34}\prod_{i=7}^{9}D_i^{35},
\qquad
\det V[U,U]=K\prod_{i=1}^{9}D_i^{16},
\qquad
J=\mathrm{RHS}(1)=\frac{K}{\prod_{i=1}^{6}D_i^{18}\prod_{i=7}^{9}D_i^{19}}.
\]
These are evaluated identities at the stated weights. Modulo \(1{,}000{,}000{,}007\), the respective residues \((\det V,\det V[U,U],J)\) are \((160815132,517198651,4119286)\).

All 4,536 chirotope sign relations checked for \(N\) passed, as did all 30,240 for each lifting. Both liftings contract to \(N\), so its Pappus obstruction applies to both. Cocircuit enumeration gave 122 feasible topes in each, 74 unbounded and 48 bounded. Fraction-free elimination on the two separator matrices and independent Möbius inversion on the common flat lattice gave the equality above. This rules out the proposed discrepancy at this specialization; it does not prove the multivariate identity.
