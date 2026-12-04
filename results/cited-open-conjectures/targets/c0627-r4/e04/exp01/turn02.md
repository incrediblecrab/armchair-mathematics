REPORT:
Every length-68 sequence over \(C_9^4\) supported on nine points has a 36-term zero sum. The exact computation confirms the hypothesis: **none of the 3,880,197 cap-and-label cases missed**. Nine-point supports are therefore ruled out as counterexamples; this does not settle Conjecture 1.1 for larger supports.

| Affine dimension | Nine-point caps containing the fixed frame | Cap-and-label cases | Valid coefficient patterns per case |
|---|---:|---:|---:|
| At most 2 | 0 | 0 | — |
| 3 | 18 | 162 | exactly 36 |
| 4 | 431,115 | 3,880,035 | 3–17 |

The census is exhaustive because every cap of affine dimension \(d\) can be normalized to contain \(0,e_1,\ldots,e_d\). For each cap and each possible restricted label \(j\), the DP counted vectors \(c\) with \(0\le c_j\le1\), \(0\le c_i\le2\) otherwise, \(\sum c_i=12\), and \(\sum c_i a_i=0\) in \(\mathbb F_3^d\). Each pattern selects \(3c_i\) copies of the original point \(g_i\), giving a 36-term zero sum **for every lift** of the residues.

The minimum of three patterns was attained, for example, on the ordered support
\[
(0,e_1,e_2,e_3,e_4,(1,1,0,0),(1,0,1,0),(1,1,0,2),(1,2,1,2)).
\]
Give \(e_4\) multiplicity 4 and every other point multiplicity 8. One witness uses counts \((3,6,3,0,3,6,3,6,6)\): its length is 36 and its integer coordinate sum is \((27,27,9,27)\). Direct binomial weighting of all three patterns gives exactly **1,295,321,137,152** indexed 36-term zero sums using multiples of three at each point.

Finally, nine copies of any point already give a 9-term zero sum. Otherwise the deficits from multiplicity 8 total four, so every point supplies a triple and at most one fails to supply two. Equal residues then give a 9-term zero sum using six copies and three copies; three distinct collinear residues give one using three copies each. The established 9-to-36 deduction covers both cases, leaving exactly the caps tested above.
