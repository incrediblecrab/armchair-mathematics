REPORT:

No counterexample exists for \(E_7\) with \(J=\{3,4,5,6,7\}\). The exhaustion covered all 4,032 maximal tops and all 4,700,493 comparable pairs \(x\le w\) in \(M_J\). Exactly 1,382 pairs, across 108 tops, had \(q_w(x)=0\) and a positive witness above \(x\). **Every one had at least two positive maximal reflection neighbors, including at least one Bruhat cover.**

Degrees counted all 63 left reflections before filtering for maximality. Witnesses were propagated down quotient covers independently of detector eligibility; a detector counted only when \(tx\) itself was maximal. The exact histogram was:

| Positive maximal upward neighbors | Pairs requiring detection |
|---:|---:|
| 2 | 1,146 |
| 4 | 72 |
| 6 | 116 |
| 8 | 48 |

The proposed obstruction did occur partially: in 1,334 of the 1,382 pairs, maximality blocked at least one positive upward image. The sharpest near miss was the following pair, with digits denoting simple generators in product order:

- \(x=\) `237453423765432737437543765437`
- \(w=\) `37453412374563452341237456345234123756453423121737437543765437`

Here \(\ell(x)=30\) and \(d_w(x)=\ell(w)=62\). A direct subword check found exactly 32 upward reflection images in \(I_w\). Of these, 28 had degree 63 but were nonmaximal. The four maximal images all had length 31; their left root labels in simple-root coordinates and full degrees were `1000000`: 62, `1100000`: 63, `1221001`: 63, and `1343212`: 62. Thus even blocking 28 positive images left two defect-one covers. This rules out the ordered-\(A_2\)-pair quotient as a source of counterexamples, not the general assertion.
