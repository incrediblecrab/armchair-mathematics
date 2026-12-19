REPORT:

No counterexample in the strip. At all **2,271** tested pairs \((n,k)\), including all **751** with \(1/3\le U(n,k-1)/U(n,k)\le 2/3\), both \(R_U>1\) and \(R_b>1\). Passing from cumulative counts to individual masses **strengthened** log-concavity at every tested point. The proposed reversal is ruled out in this strip, not for untested sizes.

The mass ratio \(T=R_UR_b=P_{n,k}^2/(P_{n,k-1}P_{n,k+1})\) decreased strictly with \(k\) in each of the 257 rows. Exact rational comparisons gave:

| Search set | Minimizing \((n,k)\) | \(\lfloor 10^{24}(T_{\min}-1)\rfloor\) |
|---|---:|---:|
| Entire strip | \((501,40)\) | \(213341043067334889540718\) |
| Marked pairs | \((506,40)\) | \(219174394763990331833551\) |

The exact strip minimum margin, in compact reproducible form, is
\[
\frac{(c_{40}-c_{39})^2}{(c_{39}-c_{38})(c_{41}-c_{40})}-1,
\qquad c_j=[z^{501}]F_j(z).
\]
I computed the shared integer table \(U(n,j)=(n!)^2[z^n]F_j\) from \(F_0=1\), \(F_1=\sum_{r\ge0}z^r/(r!)^2\), and the radial Toda identity \(zF_{j-1}F_{j+1}=F_j\theta^2F_j-(\theta F_j)^2\), with \(\theta=z\,d/dz\). Successive differences gave the three masses. Thus even at the closest point, the central mass squared exceeded the product of its neighbors by more than **21.3341%** of that product.
