REPORT:
**No counterexample exists in the tested period-four wheel-cap family.** For both the shifted case \(d=1\) and the unshifted control \(d=0\), every eligible graph admits a \((5:2)\)-coloring, for every repetition count \(m\ge1\). Its five color classes are independent and count each vertex twice, so \(2W\le5A\) for every nonnegative weighting. This rules out the proposed obstruction, not counterexamples to Conjecture 1 in other families.

The family has three cyclic rows \(U_i,B_i,L_i\) of length \(4m\) and two hubs. At phase \(j=i\bmod4\), the upper rim edge, hub spoke, and spoke to \(B_i\) have lengths \(r_j,h_j,t_j\); the lower cap uses phase \(j-d\bmod4\). The shared boundary edge has length \(e_j\). All path interiors are private. The search allowed all 16 lengths to vary independently.

| Shift | Length-class vectors with no 3- or 5-cycle, \(m\ge2\) | Joint coloring rectangles covering them |
|---|---:|---:|
| \(d=0\) | 2,622,144,233 | 19,200 |
| \(d=1\) | 2,522,981,841 | 28,852 |

The exhaustive check used length classes \(1,2,3,\ge4\). A path of length at least four cannot belong to a 3- or 5-cycle in this subdivision, and every pair of target vertices admits a walk of every length at least four in both \(C_5\) and \(KG(5,2)\). Each covering rectangle came from **one joint coloring** of the four-column quotient, using the same boundary colors for both caps. That coloring repeats for any \(m\); a second SAT solver confirmed no eligible vector remained uncovered. Both targets admit \((5:2)\)-colorings.

The shift did hurt unweighted independence without increasing \(\chi_f\). For \(r=(1,3,2,1)\), \(h=(1,2,3,2)\), \(t=(1,1,2,1)\), \(e=(1,1,1,1)\), and \(m=3\), both graphs are planar, have 86 vertices and odd girth seven, but shifting drops \(\alpha\) from 48 to 42. Nevertheless **both have \(\chi_f=7/3\)**: weighting the three translates of the upper 7-cycle through \(H,U_2,U_3,U_4,H\), counting the shared hub three times, gives \(W=21\) and exact joint-transfer optimum \(A=9\); a verified \((7:3)\)-coloring matches that lower bound. All 18 exact transfer/LP comparisons likewise gave \(7/3\).
