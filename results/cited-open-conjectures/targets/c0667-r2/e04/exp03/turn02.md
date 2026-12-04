REPORT:
**No counterexample in this sector.** At each of \(n=25,26,27\), every tested tree has gap **more than 27 times** the minimum balanced-double-comet gap of the same order. The search covered all 11 qualifying eight-vertex skeletons and all 347,382 allocation orbits. The unique minimizing comet parameter was \(k=5\) at each order.

Let \(D=2^{40}\), let \(s_n\) be the sector minimum, and let \(c_n=g(C(5,n-10))\). Both interval columns give **strict integer bounds**.

| \(n\) | Allocation orbits | \(D s_n\) | \(D c_n\) | Certified \(s_n/c_n\) |
|---:|---:|---:|---:|---:|
| 25 | 68,301 | \((2550339892,2550339900)\) | \((94371860,94371868)\) | \(>27.02436\) |
| 26 | 109,262 | \((2758598466,2758598474)\) | \((47185918,47185926)\) | \(>58.46231\) |
| 27 | 169,819 | \((942088362,942088370)\) | \((23592956,23592964)\) | \(>39.93090\) |

**The same skeleton uniquely minimizes all three sector searches**, up to automorphism. On vertices \(0,\ldots,7\), its edges are \(01,05,12,23,24,56,57\). Subdivide every edge once. Attach private leaves at original vertices \((4,6,7)\) in counts \((5,0,5)\) for \(n=25\), \((5,1,5)\) for \(n=26\), and \((6,0,6)\) for \(n=27\); attach none elsewhere. The closest case is \(n=25\), with five leaves at each of two tips rather than at the fork junctions.

**Exact certificate method.** For every allocation, integer Schur elimination on \(t^2I-[\operatorname{diag}(\deg_S+a)+A(S)]\) counted adjacency eigenvalues above \(t\), with multiplicity. For every legal comet parameter, the same count used \(tI-A(C)\) directly. Each endpoint \(t\) had odd numerator over \(D\), so neither shift could be an eigenvalue of an integer principal submatrix; no zero pivot or endpoint equality was possible. Floating-point values only proposed endpoints: both eigenvalue brackets were verified by inertia before subtraction. This rules out the forked-skeleton hypothesis at these three orders, not other tree families.
