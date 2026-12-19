REPORT:
**The \(s=15\) translation-extension hypothesis is ruled out.** None of the 4,941 surviving short pairs can extend to a signable 105-factor support under the specified \(\mathbb F_3^2\) action. No quarter-turn symmetry was assumed. This gives no counterexample and does not settle Payne’s conjecture.

The obstruction applies to all mixed seeds at once. Of 397 degree-correct short seeds on each axis, 189 passed the translate-intersection test. Exactly 5,589 of the \(189^2\) labelled short pairs passed mutual intersections; every such pair covered the same two cell-edge directions on both axes. Across these pairs, the degree equations and unsigned biplane Gram identity left **60 full orbit-count profiles** under the enumeration’s row and column ordering conventions. These are necessary profiles, not constructed supports.

The exact signing certificate uses only parity. Let \(A_{ij}\) count points of orbit \(j\) on a representative block of orbit \(i\), let \(r_i,c_j\) be the orbit sizes, and put \(R=\operatorname{diag}(r_i)\), \(C=\operatorname{diag}(c_j)\). Any signing can be made translation-invariant by XORing its nine translates: each rectangle equation still has right-hand side \(1\). Its signed orbit sums \(Y=A-2D\) must therefore satisfy
\[
Y^\mathsf{T}RY=16C,\qquad Y(9C^{-1})Y^\mathsf{T}=144R^{-1}.
\]
Reducing off-diagonal entries modulo 4 gives linear equations in \(D\bmod 2\) that exclude 52 of the 60 profiles. The diagonal entries modulo 8 supply the decisive equations:
\[
\sum_{j:\,A_{ij}\text{ even}}D_{ij}=[r_i=3],\qquad
\sum_{i:\,A_{ij}\text{ even}}D_{ij}=[c_j=3]\pmod 2,
\]
with \(D_{ij}=0\) wherever \(A_{ij}=0\). The combined coefficient/augmented ranks were **\(124/125\) for 36 profiles and \(125/126\) for 24**. Thus every profile is inconsistent before any lift to a \(242\times242\) incidence matrix.
