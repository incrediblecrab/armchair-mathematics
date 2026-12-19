REPORT:

**No counterexample exists in the one-remainder \((k,n)=(3,14)\) profile.** Zero of the 130 \((\mathrm{tree},f)\) orbits survive joint witness feasibility: every orbit already fails the witness at the column leaf of the eight-vertex path. The row-leaf witness alone left 26 orbits, all with arm lengths \((1,1,4)\).

The endpoint bounds forced the path’s row-side witness sizes to be \((3,8,5,6,7,4,9)\). I independently checked the last witness before contraction over all 312 labeled seven-vertex trees and all 43 placements of \(f\) per tree. Across these 13,416 instances, **1,541,592** five-row sets passed the leaf column’s local degree test. None could support both additional columns required by the witness.

The obstruction is short. The last witness has nine rows on its tail side, leaving five rows \(Z\) outside it. Its three head-side columns include the path leaf \(c\); every edge entering them must come from \(Z\), except the witnessed edge into \(c\). Since \(c\) has augmented degree at least five and at most two high-row neighbors (its tree neighbor and possibly \(f\)), \(Z\) contains at least three low rows. Neither additional column can be low: it would have at most two high-row neighbors in \(Z\) and at most one low-row neighbor from the low–low matching, short of degree four. Both additional columns must therefore be high and adjacent to **all five** rows of \(Z\).

If \(Z\) has no high row, neither column can have its required tree neighbor. If it has one, both columns must be tree leaves. But apart from \(c\) there is at most one column leaf: the seven-vertex tree has at least two row leaves (its four row degrees sum to six) and at most three leaves total. If \(Z\) has two high rows, \(c\) needs \(f\) to reach degree five. The two additional columns must then each be adjacent in the forest to both high rows, forming a four-cycle. This exhausts the cases.

Thus no matching contraction or connectivity check is needed for this profile. The exclusion is consistent with the proposed degree property; it does not settle \(k\ge3\) in general.
