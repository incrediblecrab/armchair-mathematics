REPORT:

**No counterexample occurs in the 732 tested cases.** For every \(18\le n\le200\) and \(k\in\{4,5,6,7\}\), both the balanced contribution \(B=P_{n-1,k}P_{n+1,k}-P_{n,k}^2\) and the sum \(R\) of all other splits were strictly positive. The proposed crossover is ruled out in this range: there was never a balanced deficit to offset.

For each degree, the minimum coefficient \([x^{2k}](P_{n-1}P_{n+1}-P_n^2)=B+R\) occurred at \(n=18\):

| Degree \(2k\) | Balanced \(B\) | Remaining \(R\) | Minimum coefficient \(B+R\) |
|---:|---:|---:|---:|
| 8 | 703639433345369213011970506 | 2323009740604884018169495680 | 3026649173950253231181466186 |
| 10 | 36323708953043478573157863770 | 151045103869792428877157477832 | 187368812822835907450315341602 |
| 12 | 100739375119005247327920843870 | 507606350850680889070879481104 | 608345725969686136398800324974 |
| 14 | 38047140769675213213917408198 | 260321361750473920250018729124 | 298368502520149133463936137322 |

Relative to \([x^{2k}]P_n^2\), the margins were smallest at \(n=200\) for all four degrees. Rounded down to whole parts per million, those minima were respectively **183, 290, 419, and 596**.

The computation used Gessel’s determinants through order 13 and degree \(z^{402}\). After scaling by \((s!)^2\), the 49-prime CRT modulus exceeded \(201!\), so each count \(u_j(s)\in[0,s!]\) was reconstructed uniquely before adjacent columns were differenced. These exact results support Conjecture 1.3 on the tested diagonal coefficients only.
