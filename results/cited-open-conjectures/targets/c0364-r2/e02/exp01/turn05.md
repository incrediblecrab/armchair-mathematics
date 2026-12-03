REPORT:
**The hypothesis is ruled out in ranks five and six.** For every integral partition boundary in either rank, a hive polytope with a nonintegral half-integral vertex has **at least four** integer hives. This excludes the proposed counterexample even when the base hives are collinear. It does not settle the stretching conjecture by other mechanisms.

The exact computation covered every nonzero interior parity mask of a doubled hive \(H\), with no bound on partition size:

| Rank | Parity masks | Leaves excluded by deficient rank | Leaves certifying at least 4 base hives | Unresolved |
|---|---:|---:|---:|---:|
| 5 | 63 | 404 | 74 | 0 |
| 6 | 1,023 | 9,061 | 7,658 | 0 |

The certificate uses lower bounds \(\ell\) on the doubled rhombus slacks, initialized by their parities. Only rows with \(\ell_r=0\) can be tight; if their interior coefficient matrix lacks full rank, \(H/2\) cannot be a vertex. Otherwise, writing \(A\) for the rhombus matrix, each zero-boundary displacement \(x\equiv H\pmod 2\) satisfying \(\ell+Ax\ge0\) certifies a distinct integral base hive \((H+x)/2\). The search used \(x_i=\pm1\) at odd sites and \(x_i\in\{-2,0,2\}\) at even sites. Branching used the exact identity \(s_0-s_3=s_2-s_5=s_4-s_1\) for the six cyclic slacks at each interior site. It suffices to branch between the smallest and largest current opposite-pair differences: clipping a true difference to that interval only weakens the resulting lower bounds.

**The lower bound of four is attained.** Take \(\lambda=(3,3,1,0,0)\), \(\mu=(4,3,2,1,0)\), and \(\nu=(6,4,4,2,1)\). In interior order \((1,1),(1,2),(1,3),(2,1),(2,2),(3,1)\), the base hives are exactly
\[
(9,13,15+i,10+j,14,11),\qquad i,j\in\{0,1\}.
\]
At scale two there are exactly **10** hives: nine distinct pair sums and one additional hive, \(H=(18,26,31,21,27,22)\). Six tight rhombi at \(H\) have interior determinant \(2\), so \(H/2\) is a genuine nonintegral vertex. The proposed extra-hive mechanism occurs here, but the base coefficient is four, not three.
