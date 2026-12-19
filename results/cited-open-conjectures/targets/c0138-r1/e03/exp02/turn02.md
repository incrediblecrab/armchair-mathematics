REPORT:
No counterexample. The best non-seed mixed sum gave \(R=32/25{,}031{,}510{,}542{,}521\), far below the quartic benchmark \(32/135\). This was the maximum even before filtering for convergence, so the convergence requirement did not cost the search a better result.

The maximum occurs at \(k=17{,}487=12^4-57^2=54^4-2913^2\). The seeds \((12,57)\) and \((54,2913)\), with coefficients \((1,1)\), give \(A+B=(261,6003)\) on \(E_k\). Thus \(p/q=6003/(2\cdot261)=23/2\). The exact inequalities \((34/3)^4<17{,}487<(23/2)^4\) put the fourth root’s continued fraction in \([11;2,\ldots]\), certifying \(23/2\) as a convergent. Also \(\gcd(23,17{,}487)=1\). The score uses the full defect:
\[
d=23^4-17{,}487\cdot2^4=49,\qquad
P=49\cdot23\cdot17{,}487\cdot2=39{,}415{,}698,\qquad
R=\frac{279{,}792^2}{39{,}415{,}698^3}
=\frac{32}{25{,}031{,}510{,}542{,}521}.
\]

The first 300 qualifying \(k\) yielded 11,119 distinct \((k,p,q)\) with \(q>1\). Of 7,002 coprime candidates, only nine were convergents, all from mixed sums on distinct curves. None exceeded \(3/2\) under either gain definition. The two-seed construction is unpromising in this coefficient range; the finite scan does not establish a universal bound.
