REPORT: The proposed three-center obstruction fails at \(n=16\). I found an exact rational moment table satisfying every specified coverage and rerooting equality, all forbidden-difference zeros, nonnegativity, and the \(A_6\) positive-semidefinite constraint. This is not a tiling or a counterexample; non-tiling at \(n=16\) remains undecided.

After symmetry reduction, the LP had 772 coverage rows and 1,426 moment coordinates. The witness has 647 nonzero coordinates. Exact substitution gave zero residual in all 772 rows. Its one-center moments are
\[
q_{(5)}=q_{(4,2)}=q_{(3,3)}=\frac1{114},\qquad
q_{(3,2,2)}=\frac{53}{6270},\qquad q_{(2^4)}=\frac9{1045}.
\]
Thus for each of the six marked 4-cycles, the 48 possible 5-cycle centers contribute \(48/114=8/19\), and the 66 possible \((4,2)\) centers contribute \(66/114=11/19\). Both branches survive in the **same** table.

The \(360\times360\) PSD block has an exact certificate: it is \(\mathbb E[\mathbf1_D\mathbf1_D^\top]\) for a random compatible subset \(D\subset A_6\) containing the identity. Give mass \(3/4\) uniformly to the 1,380,504 compatible four-element subsets containing the identity, and mass \(11/114\) to the singleton. For pairs \(D=\{1,u\}\), distribute the following total masses uniformly within each type of \(u\): \(35760/1092899\) for \((5)\), \(88185/1092899\) for \((4,2)\), and \(525895/13114788\) for \((3,3)\). These masses sum with the first two to one. So even requiring the \(A_6\) block to come from **actual local packings**, rather than merely to be PSD, gives no contradiction.
