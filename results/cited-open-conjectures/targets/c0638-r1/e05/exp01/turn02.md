REPORT:
**No counterexample in either band.** Exact fixed-size occupation bounds certify \(G>0\) at all **137** requested pairs. The relative certified margin decreased strictly with \(k\) in both rows, but stayed above \(0.01955\) at \(n=1024\) and \(0.00958\) at \(n=4096\). No bounds overlapped, so no Toda reconstruction was needed.

Let \(D=L_k^2-U_{k-1}U_{k+1}\) and \(r=D/L_k^2\). These certify \(G/(n!)^2\ge D\) and \(G/P_{n,k}^2\ge r\). Both margins attained their minimum at the last \(k\) in each band. Each entry \(a\times10^e\) below denotes the **exact enclosure** \([a,a+1)\times10^e\).

| \(n\) | Tested \(k\) | Minimizing \(k\) | Minimum relative margin \(r\) | Minimum absolute margin \(D\) |
|---:|:---|---:|:---|:---|
| 1024 | 84–124 | 124 | \(195564518847972971\times10^{-19}\) | \(274615475880174960\times10^{-121}\) |
| 4096 | 153–248 | 248 | \(958000672168049815\times10^{-20}\) | \(255792470436631231\times10^{-213}\) |

For reproduction, set \(T_nH=n![z^n]e^zH\) and use the kernel for sites \(\lambda_i-i+1\),
\[
K_{ab}=\sum_{t\ge0}J_{a+t}(2\sqrt z)J_{b+t}(2\sqrt z).
\]
The computation extracted \(U_j=T_nK_{jj}\) and the pair correction
\[
B_j=T_n\sum_{b=j+1}^{n-j-1}\bigl(K_{jj}K_{bb}-K_{jb}^2\bigr),
\qquad L_j=\max(0,U_j-B_j).
\]
The extraction agreed with independent RSK shape enumeration at \(n=15\), \(2\le j\le7\).

The largest \(B_k/U_k\) occurred at the **first** tested site in each row: below \(4.3\times10^{-19}\) at \((1024,84)\) and \(6.3\times10^{-18}\) at \((4096,153)\). Thus the hypothesis is supported in both bands: a second occupied site above \(k\) is too rare to reverse the curvature there. This does not settle Chen’s conjecture outside the tested pairs.
