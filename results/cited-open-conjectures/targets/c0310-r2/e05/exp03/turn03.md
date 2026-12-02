REPORT:

No counterexample. All **1,555 ordinary coefficients** of the three widening-gap minors are strictly positive. Each coefficient list is symmetric and increases strictly to its midpoint, ruling out an off-center negative band at all three tested ranks.

| Rank \(r\) | Degree \(D\) | Positive coefficients | Peak index of \(c_kv^{D-k}\) for \(v=1,2,4\) | \(c_{D/2}\bmod 1{,}000{,}000{,}007\) |
|---:|---:|---:|:---|---:|
| 16 | 318 | 319 of 319 | 159, 121, 87 | 410507725 |
| 20 | 502 | 503 of 503 | 251, 192, 139 | 888765136 |
| 24 | 732 | 733 of 733 | 366, 281, 203 | 530066197 |

For reproduction, take \(i_u=u\), \(j_u=u+\lfloor u^2/(r-1)\rfloor\) for \(0\le u<r\). From (8.1), \(C_n(1,t)=\prod_{h=1}^n(h+(n+1-h)t)\). I evaluated \(F(t)=\det[C_{i_u+j_w}(1,t)]\) by integer fraction-free elimination at \(t=0,\ldots,D\), then expanded the exact Newton interpolant \(\sum_{q=0}^D\Delta^qF(0)\binom tq\) in ordinary powers of \(t\). Homogeneity makes \([t^k]F(t)\) exactly the requested bivariate coefficient \([a^{D-k}b^k]\), so the sign counts do not rely on the modular checksums.

The independent degree-eight moment screens also passed: all **279** nonempty principal minors of the nine \(5\times5\) moment matrices and all **69,840** adjacent-node localized principal minors were strictly positive. Full interpolation, rather than those screens alone, excludes individual negative coefficients here. The evidence supports the conjecture but does not settle other minors or ranks.
