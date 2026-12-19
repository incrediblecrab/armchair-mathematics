REPORT:
No counterexample exists on the specified supports for \(s\ge4\) and \(|d|\in\{1,2\}\), at any height. Across all 92 choices of \(r\), the Pell search found **434 distinct coprime pairs of gap 1 and 82 of gap 2**. These yielded **51 distinct admissible presentations**: 40 of gap 1 and 11 of gap 2. None exceeded \(3/2\) under either numerator convention.

The \(r=109\) run recovered Reyssat at the fundamental unit \(6436342+128547\sqrt{2507}\). It maximized both exact threshold scores. With \(23^5-109\cdot9^5=2\) and \(P=2\cdot23\cdot109\cdot9=45126\),
\[
\frac{6436341^2}{45126^3}=\frac{4782969}{10609624}<1,\qquad
\frac{6436343^2}{45126^3}=\frac{3404825447}{7552609128}<1.
\]
The runner-up was \(3^4-5\cdot2^4=1\), with smaller-term score \(32/135\).

**Why the search is complete:** Of 2,943 distinct squarefree \(H>1\), 443 had a fundamental Pell coefficient \(y_1\) smooth on at least one corresponding support. The others cannot contribute because \(y_1\mid y_n\). For each surviving support, the search covered \(n\le\max(30,1+\max S)\); beyond this, a primitive Lucas divisor \(\ell\) would satisfy \(n\mid\ell\pm1\), forcing \(\ell\notin S\). An independent enumeration through the largest recovered term, \(6436343\), reproduced all 51 presentations and certified convergence by exact integer comparisons.

Of the 51 presentations, 44 used maximal \(q\), only seven had \(q\ge2\), and none had a denominator with two distinct prime factors. Nine lay outside the prior unrestricted search box; the only one with \(q\ge2\) reused Reyssat’s pair as \(23^5-26487\cdot3^5=2\), with score \(9/10609624\). This support family is exhausted: the evidence favors the bound here, without settling the universal conjecture.
