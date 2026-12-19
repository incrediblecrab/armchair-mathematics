REPORT:

**No counterexample on the growing-deficit grid.** All 30 tested coefficients \(D=[x^{m+n-h}](P_{m-1}P_{n+1}-P_mP_n)\) were strictly positive. Each was computed by summing squared hook-length dimensions over every tail partition \(\mu\vdash t\) to obtain \(B_t(s)\), then taking the full convolution difference over \(0\le t\le h\).

Write \(R=[x^{m+n-h}]P_mP_n\) and \(Q=m^2D/((n-m+1)hR)\). For every tested \(h\), the smallest \(Q\) occurred at \(m=h^2/2,\ n=m+1\):

| \(h\) | \(\lfloor 10^{12}\min Q\rfloor\) |
|---:|---:|
| 16 | 952352814616 |
| 20 | 959585380291 |
| 24 | 965030177135 |
| 28 | 969228309264 |
| 32 | 972547633574 |

The weakest normalized case was \((h,m,n,d)=(16,128,129,241)\). Its exact values were \(D=\texttt{52707878873431955275076318984787164986930351317019558960}\) and \(R=\texttt{28336592877149980500442954792548860681054465819632898413040}\), giving \(Q=512D/R\).

For each fixed \(m/h^2\) and gap \(n-m\), \(Q\) increased toward 1 as \(h\) increased. The predicted warning sign—a normalized surplus falling toward zero—did not appear. This scale looks unpromising for finding a counterexample; the evidence supports Conjecture 1.3 but does not prove it.
