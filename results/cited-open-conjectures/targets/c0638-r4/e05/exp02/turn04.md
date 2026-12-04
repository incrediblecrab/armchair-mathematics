REPORT:

**No counterexample.** All 12,357 edge-window centers in target rows \(N=n+1=513,\ldots,1024\) had \(D_k(Q)=Q_k^2-Q_{k-1}Q_{k+1}>0\), where \(Q_j=P_{N,j}\). The unique weakest relative gap was at \((N,k)=(1005,76)\):
\[
\left\lfloor 10^{24}\frac{D_{76}(Q)}{Q_{76}^2}\right\rfloor
=43866731951875350643372.
\]
Thus even the weakest gap exceeded \(4.38\%\) of the squared center mass.

**One-step erosion occurred, but not at the turning point.** Compared with \(N^2D_k(P_n)\), the new gap decreased at 3,416 centers and increased at 8,941. In every one of the 512 rows, the change switched sign exactly once as \(k\) increased, from negative to positive. Every decrease had \((k+1)^2-4N<0\). At all 115 prescribed target-size centers for \(23\le m\le45\), covering both parities, the gap **increased**. It also increased at all 115 centers when the prescribed sizes were interpreted as parent rows instead.

For the exact split \(Q=S+I\), both within-group gaps and the cross term \(X=D_k(Q)-D_k(S)-D_k(I)\) were positive at every tested center. Moreover, \(X^2<4D_k(S)D_k(I)\): even reweighting arrivals by any \(t\ge0\) leaves \(D_k(S+tI)>0\) there. **The proposed mixing mechanism looks unpromising as a source of counterexamples; the unrestricted conjecture remains open.**

The signs were computed on integers: reconstruct \(C(N,j)=(N!)^2[z^N]F_j(z)\) by the radial Toda recurrence with CRT modulus exceeding the largest row factorial, then difference adjacent cumulatives to obtain the masses. A separate discrete Painlevé–Szegő recurrence matched all 13,939 band cumulatives and all 496 additional priority cumulatives modulo the unused prime 65,537.
