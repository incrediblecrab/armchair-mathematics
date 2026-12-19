REPORT:
No counterexample occurs in the proposed window. All **2,672** comparisons were strictly positive: 334 consecutive sizes, eight offsets per size, no equalities.

The unique smallest ratio occurred at \((n,k)=(381,47)\), with \(j=8\). The reconstructed integers give the exact bounds
\[
1.073279212069090
<
\frac{P_{381,47}^{\,2}}{P_{381,46}P_{381,48}}
<
1.073279212069091.
\]
I computed the counts by radial Toda iteration modulo 106 primes whose product exceeds \(384!\), then compared integer products after CRT reconstruction. Independent condensation of Gessel’s determinant reproduced the minimizing triple and all 2,672 signs.

**The lattice effect is visible but does not reverse the inequality.** At every size the ratio decreased strictly from \(j=1\) through \(j=8\). At \(j=8\) it dropped at all 25 increases of \(\lfloor2\sqrt n\rfloor\). The minimum came immediately after the final jump: \(4\cdot381=39^2+3\). Even there, the squared center count exceeded the neighboring product by more than 7.32%. This rules out the counterexample hypothesis on the specified window, not beyond it.
