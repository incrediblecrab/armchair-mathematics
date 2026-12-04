REPORT:
No counterexample. The actual gap \(D=P_k^2-P_{k-1}P_{k+1}\) was strictly positive at all **221 distinct centers** tested. The fixed ceiling produced a loss, but never erased half the capped gap. At every conditional-median switch, the cross term strengthened the inequality rather than weakening it.

| Test | Distinct centers | Where \(D/P_k^2\) was smallest | Exact \(\lfloor 10^{24}D/P_k^2\rfloor\) there |
|---|---:|---|---:|
| Ceiling, \(n=m^2,\ 23\le m\le40,\ k=2m-d,\ m\le d^2\le9m,\ d>0\) | 202 | \((1600,73)\) | 128242147750883237995748 |
| Median band, \(n=1024\), excluding centers already tested by the ceiling | 5 | \((1024,63)\) | 89219236335220579080602 |
| Median band, \(n=2048,\ 77\le k\le90\) | 14 | \((2048,90)\) | 67259120202583058773807 |

**Ceiling.** Let \(L=P_{k-1}H_{k+1}(2)\), where \(H_{k+1}(2)\) counts shapes with \(\lambda_1=\lambda_2=k+1\), weighted by \((f^\lambda)^2\). The capped gap is exactly \(D+L\). In every square row, both \(L/(D+L)\) and \(D/P_k^2\) decreased strictly as \(k\) increased. The largest restoration loss relative to the capped gap occurred at \((1444,58)\), with
\[
\left\lfloor10^{24}\frac{L}{D+L}\right\rfloor=492611184961865079635293.
\]

**Conditional median.** The lower medians of \(j-\lambda_2\), conditional on \(\lambda_1=j\), were `1,1,2,2,3,3,4,4,5,6,6,7,8,9` at widths \(51\)–\(64\) for \(n=1024\), and `1,2,2,2,3,3,4,4,5,6,6,7,8,9,10,10` at widths \(76\)–\(91\) for \(n=2048\). There were **25** center–cutoff pairs where \(j-\lambda_2>d\) changed majority status across a triple with \(d\) held fixed. Write \(A_j\) for that class, \(B_j=P_j-A_j\), and \(W\) for the sum of their two within-class gaps. Both gaps were positive in every case, and the cross term \(X=D-W\) satisfied
\[
\frac{W}{50}<X<\frac{18W}{25}.
\]
Thus neither version of the cutoff looks promising as a counterexample mechanism in these bands. This does not settle Chen’s conjecture elsewhere.

**Exact reconstruction.** Let \(Q_a(n,j)\) count width-\(j\) permutations with \(j-\lambda_2\ge a\). Transposing the RSK shape and fixing its \(a\) shortest columns to height one gives, with \(s=j-a\) and \(\theta=z\,d/dz\),
\[
Q_a(n,j)=\left(\frac{n!}{a!}\right)^2
[z^{\,n-j+\binom{s}{2}}]\det_{0\le i,h<s}
\left(\theta^{i+h}\sum_{y\ge0}\frac{z^y}{(y!)^2(y+a+1)^2}\right).
\]
Here \(P_j=Q_0(n,j)\), \(H_j(2)=Q_0(n,j)-Q_1(n,j)\), and \(A_j=Q_{d+1}(n,j)\). Each count was reconstructed with a CRT modulus exceeding \(n!\); all gap signs were taken **after** integer reconstruction.
