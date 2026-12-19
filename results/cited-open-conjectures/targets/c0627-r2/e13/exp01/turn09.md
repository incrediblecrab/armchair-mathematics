REPORT:

**No counterexample.** The equal-pair argument proves that every 25-term sequence in \(C_3^5\) on at most 13 support points has a 15-term zero sum. At \((q,k,r)=(9,5,5)\), the resulting packet tests certify \(N_{45}>0\) for **all 141 outstanding maximum-eight multiplicity patterns, for every placement and every lift**. Together with the 129 previously covered patterns, this closes all 270 thirteen-point maximum-eight patterns, not the unrestricted conjecture.

**Ternary certificate.** Two disjoint zero-sum triples suffice by the block reduction. Otherwise, enumerating the positive multiplicity partitions of 25 with at most 13 parts and \(\sum_i\lfloor m_i/3\rfloor\le1\) leaves exactly eight patterns. Each has at least ten disjoint equal pairs and at most four multiplicity-one labels.

Let the pair labels have affine rank \(h\). If a maximum independent matching has size \(t<h\), all unmatched labels lie in one coset of the matched difference span; some matched edge lies outside it. Modulo the other \(t-1\) differences, normalize that edge to \(a=(1,1), b=(0,1)\) and two unmatched labels to \(c=(0,0), d=(\delta,0)\). For \(\delta=0,1,2\), the determinants of the two possible rewirings are respectively \((1,1),(2,0),(0,2)\) modulo three. At least one rewiring always increases the matching.

The resulting \(h\) edges let exactly \(2h\) reserved terms realize every sum in the translated flat. At \(h=5\), take all five unreserved terms; at \(h\le3\), at least \(15-2h\) unreserved terms lie in the flat. At \(h=4\), the nine unreserved terms have at most four nonzero quotient residues. Across all 15 quotient multiplicity profiles, the **minimum indexed count of seven-term quotient zero sums was one**. Thus every branch gives exactly 15 terms.

**Reclassification at nine.** Of the 141 patterns, 65 have at least ten heavy labels (multiplicity at least six); the proposed ten-label reserve exists exactly when their projections have affine rank five. The other 76 patterns have seven, eight, or nine heavy labels. Smaller matched reserves and tagged block extraction close every heavy rank at most three, and rank four with at least nine heavy labels. The remaining template counts were:

| Heavy labels | Affine rank | Fixed-basis templates | Certified by six matched heavy labels | Certified by a full heavy layer | Remaining templates, all certified using light packets |
|---:|---:|---:|---:|---:|---:|
| 7 | 4 | 6,561 | 6,451 | 0 | 110 |
| 7 | 5 | 243 | 156 | 0 | 87 |
| 8 | 4 | 531,441 | 531,441 | 0 | 0 |
| 8 | 5 | 59,049 | 57,276 | 993 | 780 |
| 9 | 5 | 14,348,907 | 14,333,067 | 15,840 | 0 |

These are exhaustive counts after fixing an ordered affine basis; repeated projections were allowed. The six-label test reserves 12 equal triples whose six-packet sums contain a linear three-space \(U\) of carry values. The remaining 49 terms force a 27-term sum in its triple image, since the quotient tagged by \(C_{27}\) has Davenport constant 49. Six reserved packets cancel it, giving exactly \(27+18=45\) terms. For the 780 residual eight-heavy templates, **every** placement of one light packet sufficed; for the residual seven-heavy templates, no placement survived three light packets. No lift search was needed.
