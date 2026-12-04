REPORT:

**Neither construction can produce a counterexample for \(n>8192\), at any radius.** Exact integer bisection through even \(b=400\) tested 13,839 five-layer pairs and 13,756 signed-jump pairs. The first ratio was already above target at the lower endpoint for 1,383 pairs; for the remaining 26,212 it crossed strictly between consecutive integers. There were no exact hits.

An arithmetic obstruction rules out all larger radii as well. Multiplying the two required ratio equalities gives
\[
R(0,b)=\frac{(m-b+1)\cdots m}{(m+1)\cdots(m+b)}
      =\frac{a^2}{2(b-a)(b+a)}.
\]
If \(m\ge3b\), the \(2b\) consecutive integers on the left are all greater than \(2b\). By the Sylvester–Schur theorem, their product has a prime divisor \(p>2b\). Only one of those integers can be divisible by \(p\), so \(p\) survives in the reduced numerator or denominator. But every factor on the right is smaller than \(p\).

If \(m<3b\), then \(n>8192\) forces \(b\ge1366\). Reordering the same factors gives the exact bound
\[
R(0,b)^{-1}
=\prod_{j=0}^{b-1}\left(1+\frac{b}{m-j}\right)
>(1+1/3)^b>\frac{\binom b3}{27}>2b^2.
\]
The required inverse is \(2(b^2-a^2)/a^2<2b^2\), again impossible. This eliminates the proposed hypothesis, not counterexamples from other profiles; the conjecture remains unresolved.
