REPORT:
No counterexample occurs among the 285 prescribed shapes. For all three cores and every \(2\le L\le96\), the constant coefficient is zero and every nonconstant coefficient is strictly positive.

| Core \(C\) | Positive coefficients checked | Forbidden linear coefficient, \(L=2\) | Forbidden linear coefficient, \(L=96\) |
|---|---:|---:|---:|
| \((6,4,2)\) | 5,795 | \(-1/280\) | \(-2087/34118094920\) |
| \((7,4,3,1)\) | 6,080 | \(-43/25740\) | \(-137/27108684330\) |
| \((8,5,3,1)\) | 6,270 | \(-41/45045\) | \(-647/148983861780\) |

I counted core fillings by the step at which the top-right cell entered the chain of order ideals, then subtracted exactly the rows whose first entry exceeded that cell’s value. For each \(m=|C|+L\), I interpolated the degree-\(m\) count from its integer values at \(t=0,\ldots,m\) by exact finite differences and checked it at \(t=m+1\).

For each core, the forbidden linear coefficient increased at all 94 successive steps but stayed negative. Since the unrestricted product has zero linear coefficient, the valid count’s linear coefficient decreased but stayed positive. The proposed mechanism therefore fails throughout the tested range; this supports the conjecture there without settling larger arms or other skew shifted shapes.
