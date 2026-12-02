REPORT:

**No counterexample exists in this family.** For every \(b,t\) and every connector meeting both cores, \(R>\lambda_2+1\). This rules out the cut-vertex hypothesis, not the general conjecture.

Write \(k=b+3t+4\) for the order of each core and \(e_0=\binom{k}{2}-6t\) for its edge count. The cores have the same Perron root \(\rho\): conjugating by \(J_4/2-I_4\) on the switching clique fixes full neighborhoods and complements the two-element neighborhoods. Deleting the connector therefore leaves two leading eigenvalues equal to \(\rho\), so interlacing gives **\(\lambda_2=\rho\) exactly**, regardless of the attachments.

Let \(L\) be the connector degree and \(\delta_0=b+3\) the minimum old degree. If \(L\le4\delta_0\), the old edge-weight loss charged to a selected vertex of old degree \(d\) is at most
\[
\left(1-\sqrt{\frac d{d+1}}\right)\sqrt{\frac d{\delta_0}}
=\frac1{\sqrt{L(d+1)}}\sqrt{\frac L{\delta_0}}\,
  \frac{\sqrt d}{\sqrt{d+1}+\sqrt d}
<\frac1{\sqrt{L(d+1)}}.
\]
Thus each new edge pays for its endpoint’s loss, and Corollary 4 gives \(R>R(H)+R(H')\ge\rho+1\).

**All survivors \(L>4\delta_0\) admit one exact certificate.** Since \(L\le2k\), integrality gives \(3t-b\ge3\). Hong’s bound gives \(\rho^2\le2e_0-k+1\), and
\[
(k-2)^2-(2e_0-k+1)=6t-2b-5\ge1.
\]
Hence \(\rho<k-2\). Put \(\Lambda=\lambda_1\) of the attached graph and \(h=\Lambda-\rho\). Splitting the Rayleigh quotient into connector and core coordinates bounds \(\Lambda\) by the top eigenvalue of \(\left(\begin{smallmatrix}0&\sqrt L\\\sqrt L&\rho\end{smallmatrix}\right)\), so \(L\ge\Lambda h\). Consequently
\[
m-\Lambda(\rho+1)
=2e_0+L-\Lambda(\rho+1)
\ge k-1-\rho+h^2-h
\ge k-1-\rho-\tfrac14
>\tfrac34.
\]
Theorem 2 now yields \(R-(\lambda_2+1)>3/(4\Lambda)>0\).

For an exact census at \(b=1,t=2\), I summed the edge weights for all **10,566** surviving twin-class count vectors. The minimum gap at fixed \(L\) decreased at every step from \(L=17\) to \(22\). The minimum over survivors occurred when the connector met **all 22 core vertices**; even there,
\[
\frac{2215}{1000}<R-\lambda_2-1<\frac{2216}{1000},
\]
using integer-square-root bounds on the edge sum and rational isolation of \(\rho\), the largest root of \(x^4-7x^3-11x^2+19x+22\).
