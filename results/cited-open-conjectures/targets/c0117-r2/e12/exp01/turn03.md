REPORT:

**No counterexample at any of the four parameters.** The parity obstruction is real, but the full coefficient \(D=[x^d](P_{s-1}P_{s+1}-P_s^2)\) is positive in every case. Even at \(t=41\), \(D\ge 2.412\times10^{766}E\), where \(E\) is the entire rectangle-pair loss.

Let \(B=[x^d]P_s^2\). The integers \(c,e\) below certify the exact bounds \(c\,10^{e-3}E\le D<(c+1)10^{e-3}E\).

| \(t\) | \(s=m=n\) | \(d\) | \(\lfloor 10^{12}D/B\rfloor\) | \(c\) | \(e\) | \(D\bmod 1{,}000{,}000{,}007\) |
|---:|---:|---:|---:|---:|---:|---:|
| 41 | 492 | 205 | 1,816,984,058 | 2412 | 766 | 464,660,558 |
| 43 | 516 | 215 | 1,731,516,102 | 5002 | 814 | 690,301,637 |
| 45 | 540 | 225 | 1,653,729,555 | 4608 | 863 | 771,357,161 |
| 47 | 564 | 235 | 1,582,633,147 | 1783 | 913 | 177,324,264 |

I computed Gessel’s cumulative counts using the Bessel sigma recurrence modulo 162 primes. Their product exceeds \(565!\), so Chinese remaindering recovers the counts exactly. I differenced adjacent widths **before** convolution. The hook-length calculation included all four ordered negative rectangle splits, with first widths \(t,2t,3t,4t\); the positive product had none.

The relative margin \(D/B\) decreases across the four tests, but \(D/E\) increases. Thus the non-rectangle remainder \(D+E\) exceeds \(E\) by a growing factor, the opposite of the witness condition \(D+E<E\). This rules out the proposed obstruction at these parameters, not a counterexample elsewhere.
