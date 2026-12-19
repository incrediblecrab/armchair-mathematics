REPORT:

**No counterexample in the 640 tested pairs.** For every \(513\le n\le640\), I tested the five centers \(k=h-2,\ldots,h+2\) around the least LIS median \(h\). Writing \(D_k(A)=A_k^2-A_{k-1}A_{k+1}\), the exact normalized gap \(D_k(P)/P_k^2\) decreased strictly across all five centers in every row. Its minimum was at \((632,48)\), where
\[
\left\lfloor10^{24}\frac{D_{48}(P)}{P_{632,48}^2}\right\rfloor
=120386763759525431809203.
\]
Thus even the weakest gap exceeded \(12\%\) of the squared central mass.

**The transpose split produced cancellation, but not enough to reverse the sign.** For the maximum and minimum masses \(X,Y\), both \(D_k(X)\) and \(D_k(Y)\) were positive at all 640 centers. Set \(W=D_k(X)+D_k(Y)\) and let \(R=4D_k(P)-W\) be the cross term. It was negative at 185 centers and positive at 455. The minimum \(R/W\) occurred at \((532,44)\), with \(\lfloor10^{24}R/W\rfloor=-103038124571963613258423\): the strongest cancellation removed less than \(10.304\%\) of \(W\).

For reproduction, the cumulative counts were computed as
\[
(n!)^2[z^{n+\binom j2}]
\det_{0\le a,b<j}\left(\sum_{x\ge0}\frac{x^{a+b}z^x}{(x!)^2}\right),
\]
using all \(x\) for \(C_j\) and \(x\le2j-1\) for the square count \(S_j\). Integer reconstruction used a CRT modulus exceeding \(n!\) before differencing: \(X=\Delta S\), \(Y=2\Delta C-\Delta S\), and \(P=\Delta C\), with \(\Delta\) the backward difference. This mixture mechanism looks unpromising in the tested median window; the computation does not settle the conjecture elsewhere.
