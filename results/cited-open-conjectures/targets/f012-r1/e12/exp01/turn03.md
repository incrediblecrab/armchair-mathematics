REPORT:

**The eight-dimensional fan hypothesis holds.** Every complete rational simplicial \(C_{12}\)-fan has a nonzero invariant in grades 3 and 4. The fixed-slice trace bounds eliminate every candidate before the overlapping-translate or two-facets-per-ridge tests are needed. With the reciprocal reduction in the research log, this extends the exclusion for Question 4.36 to \(C_{12}\)-polytopes of ordinary \(h^*\)-degree at most **eight**, in any ambient dimension. It does not settle the general question.

Write \(H_o\) for the grade-\(k\) trace of an element of order \(o\) on the fan ring. The sum to test is
\[
S=H_1+H_2+2H_3+2H_4+2H_6+4H_{12}.
\]
Here \(H_1\ge1\): the ring is generated in degree one and its eighth graded piece is nonzero. By the supplied order-six pooling bound \(H_2+2H_6\ge0\) and prime-power trace nonnegativity, only \(H_{12}<0\) needs screening.

Of the 126 rational representation types in dimension eight, 71 are nonfaithful and covered by the smaller cyclic groups. Of the 55 faithful types, 28 have a generator-fixed direction. A ray in the fixed slice has a carrier consisting of one ray cycle. A cycle of length at most four lifts either target grade from its complete link, using the lower-dimensional result. Otherwise every such carrier is a six-cycle. Two distinct six-cycles cannot share an eight-cone, so the fixed slice is a line. The only faithful type left is \(\Phi_1\Phi_2\Phi_3\Phi_4\Phi_6\); its two half-lines give generator trace polynomial \((1+t^6)(1+t^2)\), zero in both target grades.

For the **27 faithful fixed-free types**, the generator fixes no nonconstant ray monomial, so \(H_{12}=[t^k]\det(I-tg\mid W)\). Exact multiplication gives the following exhaustive negative rows. A tuple lists the cyclotomic indices of \(W\). The ray-multiset column counts orbit-length multisets passing the permutation-module surjection and \(f_0\le8-4H_{12}\) tests.

| \(k\) | Type | \(H_{12}\) | Ray multisets | Decisive trace | Lower bound on \(S\) |
|---:|---|---:|---:|---|---:|
| 3 | \((3,4,6,6)\) | −2 | 1 | \(H_6=22\) | 37 |
| 3 | \((4,4,4,6)\) | −3 | 2 | \(H_6=41\) | 71 |
| 3 | \((4,4,6,6)\) | −6 | 16 | \(H_6=30\) | 37 |
| 3 | \((4,6,6,6)\) | −10 | 60 | \(H_6=22\) | 5 |
| 4 | \((2,2,2,2,12)\) | −4 | 4 | \(H_4=14\) | 13 |
| 4 | \((2,2,3,12)\) | −2 | 2 | \(H_3\ge6\) | 5 |
| 4 | \((3,3,12)\) | −1 | 0 | \(H_3=19\) | 35 |
| 4 | \((6,6,12)\) | −1 | 0 | \(H_3=19\) | 35 |

Every decisive trace shown as an equality is another fixed-free determinant coefficient. The one inequality can be checked directly. For \(W=(2,2,3,12)\), \(g^2\) and \(g^4\) fix the same plane, on which \(g\) acts by \(-I\). The \(g^2\)-type is \((1,1,3,6,6)\), so a fixed-slice ray carrier has length 1 or 3, and two length-3 carriers cannot be adjacent: they would require two \(\Phi_3\) summands. Squaring preserves these odd cycles. If the plane fan has \(R\) rays and \(y\) length-3 carriers, then \(R\ge4\) and \(2y\le R\). With \(q_j=t^j/(1-t^j)\), counting fixed monomials by their supporting cone gives the exact quartic trace
\[
H_3=[t^4](1-t)^2\Phi_3(t)^3
\bigl(1+(R-y)q_1+yq_3+(R-2y)q_1^2+2yq_1q_3\bigr)
=7R-10y-2\ge6.
\]

The facet subset-sum test alone left all 79 cubic and 6 quartic ray multisets with orbit coverage by potentially bad facet profiles. The trace test left **none**: every lower bound on \(S\) is strictly positive, and \(S/12\) is the trivial multiplicity. There is no unresolved incidence pattern in these grades and no candidate polytope counterexample.
