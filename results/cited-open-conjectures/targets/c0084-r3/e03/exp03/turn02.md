REPORT:

No counterexample occurs for the nonspecial \(\widetilde C_3\) quotient with \(J=\{s_0,s_1,s_3\}\) through \(\ell(w)=30\). Of 702 intervals with zero defect at \(x\) and a positive witness above it, **528 had only coordinate-moving positive quotient neighbors**. Every one retained at least one positive literal maximal neighbor. Thus the predicted coordinate pattern occurs, but the predicted loss of *all* detectors does not.

| Max. \(\ell(w)\) | Maximal tops | Endpoint pairs | Zero bottoms | Zero with witness | All positive edges move | No literal detector among cases needing one |
|---:|---:|---:|---:|---:|---:|---:|
| 18 | 136 | 5,473 | 2,752 | 9 | 5 | 0 |
| 24 | 354 | 37,433 | 12,816 | 145 | 98 | 0 |
| 30 | 731 | 162,292 | 40,026 | 702 | 528 | 0 |

I computed full degrees as five plus the number of mirror neighbors in each projected subword ideal, propagated positive witnesses downward through covers, and tested each upward bisector reflection on the maximal alcove itself. Across the 702 cases, coordinate-moving positive edges **hit** the target maximum 1,114 times and **missed** 450 times; coordinate-preserving positive edges hit 231 times and missed 97 times. Exactly 219 intervals had only one surviving detector.

**A near miss is already visible at length 11.** Write reduced words in generator indices, acting rightmost first. Take \(w=31231201013\), \(x=01013\), and \(z=1201013\). The suffixes give \(x\le z\le w\), and \(d_w(x)=11\), \(d_w(z)=12\). All four positive quotient neighbors move the integral coordinate. The reflection swapping coordinates 1 and 3 sends the doubled vertex of \(x\), \((1,1,0)\), to that of \(z\), \((0,1,1)\), but cannot send \(x\) to \(z\): their lengths differ by two. Two other positive quotient edges also miss their maxima. Nevertheless, the **complete** literal maximal upward list is \(201013\) of degree **12** and \(23201013\) of degree **11**. The first is the sole detector, so this interval supports §1.2 rather than refuting it. The bounded search does not settle the general assertion.
