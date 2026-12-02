REPORT:

**The maximum for the nonagon is exactly 132.** All 76 possible exact fan sets were excluded from reaching 133 by rational clique covers. No binary decision search was needed. This verifies the hypothesis for \(n=9\); it does not settle Kalai’s conjecture for other \(n\).

The enumeration gave 429 triangulations, of which 9 are fans. For each fan-apex set \(I\), I kept precisely the nonfans sharing a chord with every selected fan. The 76 cases reduce to nine under rotations and reflections:

| Fan apices \(I\) | Cases | Surviving nonfans | Exact fractional cover cost | Family bound including fans |
|---|---:|---:|---:|---:|
| \(\varnothing\) | 1 | 420 | 130 | 130 |
| \(\{0\}\) | 9 | 290 | 130 | 131 |
| \(\{0,2\}\) | 9 | 201 | 130 | **132** |
| \(\{0,3\}\) | 9 | 202 | 89 | 91 |
| \(\{0,4\}\) | 9 | 202 | 88 | 90 |
| \(\{0,2,4\}\) | 9 | 140 | 88 | 91 |
| \(\{0,2,5\}\) | 18 | 141 | 88 | 91 |
| \(\{0,3,6\}\) | 3 | 142 | 66 | 69 |
| \(\{0,2,4,6\}\) | 9 | 98 | 68 | 72 |

**Certificate check.** Two nonfans were adjacent exactly when their six-chord masks had bitwise AND zero. An intersecting family therefore takes at most one member of each disjointness clique. After clearing a common denominator \(d\), the computation verified with integers that the nonnegative clique weights \(w_C\) satisfied \(\sum_C w_C|C\cap O|\ge d|O|\) for every triangulation orbit \(O\) under the symmetries preserving \(I\). Spreading each weight uniformly over the clique’s symmetry images gives every surviving nonfan coverage at least one. The resulting cost \(\sum_C w_C/d\) is the table’s fourth column; exact dual bounds matched in all nine cases.

Only a pair of fans with apices at distance two can occur in a family of size 132. That bound is attained: take every triangulation containing \(v_0v_2\). Every pair shares that chord, the exact fan apices are \(0,2\), and deleting the ear tip \(v_1\) leaves all \(\binom{12}{6}/7=132\) triangulations of the octagon.
