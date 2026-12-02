REPORT:
No counterexample among the 18 requested minors. All **4,826 coefficients were strictly positive**, and every minor’s coefficients increased strictly up to \(\lfloor D/2\rfloor\) before reflecting. The first repeated moment caused no sign change.

For both shifts \(s=0,9\), the grids had the following collision counts. Each count is the number of cells beyond the first occurrence of each moment index.

| Steps \((p,q)\) | Ranks tested | Repeated cells, in rank order |
|---|---|---|
| \((2,5)\) | \(5,6,7\) | \(0,4,10\) |
| \((3,7)\) | \(7,8,9\) | \(0,5,12\) |
| \((4,7)\) | \(7,8,9\) | \(0,4,10\) |

Starting from \(C_n(t)=\prod_{h=1}^n(h+(n+1-h)t)\), I computed **2,418 coefficients** through the midpoints by the specified condensation recurrence, checking every division for zero remainder. Homogeneity and symmetry give the remaining coefficients. For every minor, the constant term and coefficient sum also matched independent determinants at \(t=0\) and \(t=1\).

For an exact first-collision example, take \(I=(0,2,4,6,8,10)\) and \(J=(0,5,10,15,20,25)\). The cells indexed by \((0,10)\) and \((10,0)\) both contain \(C_{10}\). The full determinant has degree \(105\), and its coefficient of \(a^{53}b^{52}\) is
`79731651015657736914512938699612734576028184316960885897448427377300332766337267302329925616072751863903838704322939089036918027616485092884480`.

This rules out the collision threshold as a source of counterexamples for these parameters. The evidence favors the conjecture but does not prove it.
