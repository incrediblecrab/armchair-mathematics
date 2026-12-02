REPORT:

**No counterexample: all 1,952 coefficients of the two proposed minors are strictly positive.** In both minors the coefficients rise strictly from the constant term to the midpoint and then decrease symmetrically. This rules out the proposed negative interior coefficient for both shapes; it supports, but does not prove, Conjecture 8.1.

| Rank \(r\) | Column shift \(s\) | Degree \(D\) | Positive / zero / negative | Midpoint coefficient mod \(1{,}000{,}000{,}007\) |
|---:|---:|---:|---:|---:|
| 13 | 48 | 780 | 781 / 0 / 0 | 753864582 |
| 15 | 64 | 1170 | 1171 / 0 / 0 | 739743418 |

I computed \(H_{r,s}(q)=\det[f_{s+i+j}(q)]_{0\le i,j<r}\) with \(f_n(q)=\prod_{h=1}^n(n+1-h+hq)\). By homogeneity, \([q^k]H_{r,s}\) is exactly the original minor’s coefficient of \(a^k b^{D-k}\). I used root-of-unity grids of lengths 1,024 and 2,048, respectively, and signed CRT with 157 and 249 primes. Each combined modulus exceeded \(2r!(s+2r-1)^D\), so the coefficient signs are exact. Both constant terms matched \(\prod_{j=0}^{r-1}j!(s+j)!\), and both reconstructed polynomials matched independent integer determinants at \(q=1\) and \(q=2\).
