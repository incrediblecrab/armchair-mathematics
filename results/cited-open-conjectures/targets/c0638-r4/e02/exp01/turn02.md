REPORT:

No counterexample in the moving-peak search. Of **809** eligible \((n,h)\) pairs, **10** had the specified ordering reversal. All **80** gaps tested at the two sizes were strictly positive. In fact, every tested gap exceeded \(0.18427\,P_{n,j}^2\).

For \(h=18,\ldots,27\) in order, the reversal sizes \(n\) were \(122,134,147,160,174,188,203,219,234,251\). At every reversal, the largest neighbor-product ratio occurred at the **right shoulder \(j=h+2\) of the smaller size \(n\)**. Those ten maxima increased strictly.

The overall maximum was at \((n,j)=(251,29)\). Its exact value is \(ac/b^2\), where \(a,b,c\) are the three integers printed in sandbox output 1 for lengths \(28,29,30\), respectively. The exact comparison gives
\[
\left\lfloor 10^{30}\frac{ac}{b^2}\right\rfloor
=815723105938308363244612663231.
\]
The masses were differenced from cumulative counts reconstructed modulo 150 primes whose product exceeds \(512!\), so neither the reversals nor the gap signs depend on rounding.

The moving-peak hypothesis is ruled out **in the specified range**. The trend favors Chen’s inequality at these shoulders but does not settle it for other \(n,k\).
