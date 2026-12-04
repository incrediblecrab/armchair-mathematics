REPORT:

**No counterexample.** The exact two-site union bound certifies strict log-concavity at all 147 requested \((n,k)\). The correction from “occupied” to “maximum” cannot reverse the inequality anywhere in either band. No Gessel determinant reconstruction was needed.

Let \(S_k=\sum_{y=k}^{n-1}\rho(k-1,y)\) and \(G_k=(L_k^2-U_{k-1}U_{k+1})/U_k^2\). Both \(G_k\) and \(S_k/U_k\) decreased strictly with \(k\) in each band. Thus the weakest certificate was at the **right** endpoint, while the largest relative correction bound was at the **left**.

| \(n\) | Inclusive \(k\) band | Certified | \(\lfloor10^{24}\min G_k\rfloor\) | \(\lfloor10^{24}\max(S_k/U_k)\rfloor\) |
|---:|:---|---:|---:|---:|
| 1024 | 64–124 | 61/61 | 19556451884797297128436 | 72796073809761801699 |
| 2048 | 91–176 | 86/86 | 13594975501958565093872 | 55958378278132861713 |

For reproducibility, label site \(i-1\) by \(i\), put \(J_m=J_m(2\sqrt t)\), and set \(K_{ij}=\sum_{r\ge0}J_{i+r}J_{j+r}\). With \(E_n(f)=(n!)^2[t^n]e^t f\), the integer counts used were \(A_i=E_n(K_{ii})\) and \(B_i=\sum_{j=i+1}^{n}E_n(K_{ii}K_{jj}-K_{ij}^2)\). The sign test was \((A_i-B_i)^2>A_{i-1}A_{i+1}\), after checking \(A_i>B_i\). It included 50,935 nonzero pair counts at \(n=1024\) and 153,080 at \(n=2048\).

Even the weakest normalized certificate exceeds \(1.35\%\). This rules out the proposed reversal in the tested bands, not at untested parameters.
