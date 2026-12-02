REPORT:

No counterexample exists in the proposed family. I tested all **47,736 pairs** of spanning restrictions up to \(\mathrm{GL}(5,2)\times\mathrm{GL}(4,2)\): 1,326 choices for \(A\) and 36 for \(B\). In 43,659 pairs both restrictions were proper and nonuniform. The pairs produced **41,472 distinct dual Chow polynomials**, each with eight distinct negative zeros.

I computed \(H^*\) by solving \(KH^*=T\) in the incidence algebra, with \(T_j=(-x)^j\) and \(K_j=(-1)^j(1+x+\cdots+x^j)\) on rank gap \(j\). This used actual flat inclusions inside \(W\) and the stated graph-map extension counts for mixed flats.

**One exact certificate covers every pair.** Write \(H^*(x)=(1+x)^8G(x/(1+x)^2)\). Every quartic \(G\) has signs \(+,-,+,-,+\) at \(-\infty,-2,-1/2,-15/128,0\), respectively. The exact minima over the family were:

| Quantity | Minimum |
|---|---:|
| \([z^4]G\) | 11,791,811,584 |
| \(-G(-2)\) | 333,793,657,526 |
| \(2^4G(-1/2)\) | 80,896,515,784 |
| \(-128^4G(-15/128)\) | 179,098,978,056,260,864 |
| \(G(0)\) | 967,618,576 |

Thus \(G\) has one root in each of four disjoint negative intervals. Each root \(z<0\) gives two distinct negative reciprocal roots of \(H^*\), since they solve \(x^2+(2-1/z)x+1=0\).

For a reproducible proper, nonuniform example, take \(A=\{1,2,3,4,8,16\}\) and \(B=\{1,2,3,4,8\}\), reading integers as binary vectors. Its \(G\) has ascending coefficients \((1942918144,47821911420,208904460798,185693270854,16740878112)\). Thinning both restrictions changes the polynomial substantially but never breaks the same three rational separators. This rules out the hypothesis as a source of counterexamples, not Conjecture 7.3 for other matroids.
