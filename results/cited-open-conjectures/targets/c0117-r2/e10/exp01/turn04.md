REPORT:

**No counterexample.** All 3,315 full convolution margins were strictly positive. In each of the nine scans, \(D/B\) increased strictly at every gap: its unique minimum before the crossover was at \(g=0\), and its unique minimum from the crossover onward was at the crossover itself. The competing split did overtake the equal-width split, 28–35 gaps later than \(m/k\), but it never crossed back and the full margin never dipped. The plateau-dip hypothesis is dead on this grid; this does not prove Conjecture 1.3.

Here \(c\) is the first gap where \(p(m,k-1)p(m+g,k+1)>p(m,k)p(m+g,k)\). The last two columns give exact integer floors for scale; the minimizing gaps were determined by integer cross-products, not by comparing these floors.

| \(k\) | \(m\) | Last gap | \(c\) | \(\lfloor10^{15}D/B\rfloor\) at \(0\) | \(\lfloor10^{15}D/B\rfloor\) at \(c\) |
|---:|---:|---:|---:|---:|---:|
| 18 | 2592 | 288 | 172 | 23306950691 | 124114536017328 |
| 18 | 3240 | 360 | 211 | 15007112290 | 125996524618048 |
| 18 | 3564 | 396 | 230 | 12430270072 | 124495829995041 |
| 19 | 2888 | 304 | 181 | 20925164562 | 115495443634510 |
| 19 | 3610 | 380 | 222 | 13473458460 | 116668262236431 |
| 19 | 3971 | 418 | 242 | 11159943163 | 115100236965115 |
| 20 | 3200 | 320 | 190 | 18890366467 | 107946374130976 |
| 20 | 4000 | 400 | 233 | 12163241632 | 108541366782391 |
| 20 | 4400 | 440 | 255 | 10074691830 | 111871281358579 |

**Exact minima.** For each table row the two rational values are \(E_k(m,0)\) and \(E_k(m,c)\), with the following factorial expression giving them without rounding:
\[
H_j(s)=
\sum_{\substack{y_1>\cdots>y_j\ge1\\\sum_i y_i=s+\binom j2}}
\left(\frac{\prod_{i<\ell}(y_i-y_\ell)}{\prod_i y_i!}\right)^2,\qquad
L_k(a,b)=\sum_{j=1}^{2k-1}H_j(a)H_{2k-j}(b),
\]
\[
E_k(m,g)=
\frac{(m+g+1)^2L_k(m-1,m+g+1)}{m^2L_k(m,m+g)}-1.
\]
Indeed, Robinson–Schensted, conjugation, and the hook-length formula give \(p(s,j)=(s!)^2H_j(s)\); the restriction \(y_j\ge1\) selects exactly \(j\) rows, not at most \(j\).

The 18 evaluated reduced fractions are in `lis-plateau-minima-gsm33pw6.tsv.gz`, in table order, with decimal \(k,m,g\) and hexadecimal numerator and denominator. Uncompressed SHA-256: `91fe4b1c9a448327cdd9e83f6fc82956aa1a1f0d78a887d5eff89160760f287d`. The scan used exact integers; an independent Gessel-series calculation also matched all 188,838 cumulative entries modulo \(1{,}000{,}003\).
