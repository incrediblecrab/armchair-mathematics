REPORT:
No counterexample exists at \(n=15,119,125,143\). Both kernel enumerations and the complementary-support match finished at every size, so these exclusions cover **all Boolean profiles** there.

| \(n\) | Squared-norm bound \(h\) | \(a\)-kernel vectors | \(b\)-kernel vectors | Nonconstant matches |
|---:|---:|---:|---:|---:|
| 15 | 8 | 3 | 1 | 0 |
| 119 | 60 | 3 | 1 | 0 |
| 125 | 63 | 3 | 1 | 0 |
| 143 | 72 | 3 | 1 | 0 |

At each size the entire \(a\)-kernel ball was \(\{0,\mathbf1,-\mathbf1\}\), and the entire \(b\)-kernel ball was \(\{0\}\). The enumeration used saturated integer bases: every integer assignment to coordinates \(2,\ldots,h-1\) determined integral coordinates \(0,1\) uniquely. After basis reduction, exact integer Gram–Schmidt bounds included every vector of squared norm at most \(h\), including the boundary where \(\pm\mathbf1\) lie. Thus the only complementary pairs were \((\pm\mathbf1,0)\), reconstructing the two constant profiles.

At \(n=15\), independent forward differences on all \(65{,}536\) profiles confirmed the match: among nonconstant profiles, \(65{,}280\) had deficit zero, \(252\) had deficit one, and two had deficit three. The proposed assembly gives no counterexample at the tested sizes; the results support the conjecture but do not settle it for other \(n\).
