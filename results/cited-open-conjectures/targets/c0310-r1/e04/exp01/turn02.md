REPORT:

No counterexample: **all 5,566 coefficients of the 13 specified minors were strictly positive**, including every intermediate degree. The proposed cancellation mechanism is ruled out for these parameters. The evidence favors the joint positivity conjecture but does not prove it.

With \(I=(0,\ldots,r-1)\), the rank-20 two-hole case had degree \(417\) and all \(418\) coefficients positive. For the three-hole cases \(J=(I\setminus\{1,3,6\})\cup\{N,N+1,N+3\}\), all \(5,148\) coefficients were positive:

| \(r\) | Degree at \(N=r\) | Degree at \(N=2r\) | Degree at \(N=3r\) |
|---:|---:|---:|---:|
| 12 | 162 | 198 | 234 |
| 16 | 282 | 330 | 378 |
| 20 | 434 | 494 | 554 |
| 24 | 618 | 690 | 762 |

For each minor, I decoded the exact balanced-base coefficients of \(D(t)=\det[\prod_{h=1}^{i+j}(i+j+1-h+ht)]_{i\in I,j\in J}\). By homogeneity, \([t^k]D\) is the joint coefficient of \(a^k b^{S-k}\). Every expansion matched the factorial–Vandermonde edge formula, its reversal, and a separate exact determinant at \(t=1\).

The predicted edge cancellation did strengthen: for \(C_{p,u}=1/(u-p)\), the ratio \(|\det C|/\operatorname{per} C\) fell from \(5/138371\) at \(N=12\) to \(5/19538701531\) at \(N=72\). Yet in **every** full minor the coefficients increased strictly from the edge through \(\lfloor S/2\rfloor\); the only central tie was the symmetry-forced one in degree \(417\).
