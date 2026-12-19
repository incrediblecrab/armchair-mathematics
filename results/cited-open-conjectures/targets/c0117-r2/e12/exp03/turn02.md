REPORT: No counterexample. All **315** tested coefficients \(D=[x^d](P_uP_{v+1}-P_{u+1}P_v)\) were strictly positive. In every case the core \(C\) and the aggregate fringe \(D-C\) were **both strictly positive**. Widths above 96 reinforced the core rather than overturning it.

The proposed bound \(C\ge L\) certified 70 triples. For each \((u,v)\), it held exactly from \(d=156\) through the endpoint shown below. Direct convolution settled all 245 remaining triples.

| \(u=m-1\) | \(v=u+1\) | \(v=u+33\) | \(v=u+97\) |
|---:|---:|---:|---:|
| 256 | 165 | 167 | 160 |
| 320 | 163 | 166 | 159 |
| 384 | 161 | 164 | 160 |

The counts came from Gessel’s series through width 189 at the required sizes, reconstructed modulo 139 primes whose product exceeds \(482!\), then differenced at adjacent widths. The fringe inequalities were checked exactly on the grid using the **insertion numerator** \(p(s+1,j)-p(s,j-1)\), not the raw growth ratio.

With \(B=[x^d]P_{u+1}P_v\), the smallest relative margin occurred at \((m,n,d)=(385,385,190)\), where \(\lfloor10^{12}D/B\rfloor=2{,}260{,}320{,}224\). The fringe could be large: at \((m,n,d)=(257,353,190)\), it exceeded \(35C\), but in the positive direction. This rules out the proposed failure mechanism on the specified grid, not a counterexample elsewhere.
