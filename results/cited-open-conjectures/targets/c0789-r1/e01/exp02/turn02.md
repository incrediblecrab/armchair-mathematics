REPORT:
**No counterexample.** At \(s=17\), none of the 64 compact seven-mark rulers extends to the required cover of all 38 unsigned distances. The search failed before offsets were needed.

| Span of \(A_0\) | Seven-mark rulers | \((A_0,A_1)\) pairs up to translation of \(A_1\) | Four-layer covers |
|---|---:|---:|---:|
| \(\le 24\) | 0 | 0 | 0 |
| 25 | 10 | 0 | 0 |
| 26 | 14 | 8 | 0 |
| 27 | 40 | 4 | 0 |

**Increasing the span cannot help.** Send \(a\mapsto X,\ t\mapsto i\) in \(\mathbb F_9[X]/(X^7-1)\), where \(i^2=-1\). This respects the group relation since \(43\equiv1\bmod7\). Let \(F\) be the sum of the images of the marks. The 27th power inverts each mark image, so \(F^{28}\) is the projected difference histogram including the diagonal. It must vanish: the 18 diagonal terms sum to zero in characteristic three, and the required off-diagonal terms cancel in pairs \(g,zg\). Frobenius also gives \(F^{729}=F\), since \(729\equiv1\bmod28\). Hence \(F=0\).

Comparing coefficients of \(X^r\), opposite layers must have congruent mark counts modulo three in each residue class modulo seven. Since \(7-4=5-2=3\), each of the two larger layers must contain a triple in one residue class. Those triples require **12 ordered differences** in \(\langle a^7\rangle\setminus\{1\}\), which has **only 10 elements**, each allowed once.

This rules out the proposed construction regardless of offsets or span. It does not rule out other planes of order 17 or prove Payne’s conjecture.
