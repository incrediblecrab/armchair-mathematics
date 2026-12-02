REPORT:

**No counterexample was found.** The exact computations certify the proposed complement inequality for every weighted blow-up of \(\overline{C_9}\) and \(KG(9,2)\) satisfying \(2m>9n^2/16\), not just the 6,307 sampled blow-ups that met the density cutoff. This supports the hypothesis but does not settle it for all \(K_5\)-free graphs.

Write \(H=J-A\) and \(D=3n^2/4-2m\). For \(\overline{C_9}\), rotating a minimum-weight cell to position 8 and pairing the other eight consecutive cells gives a bipartite residual after subtracting a PSD matrix. Its negative energy bounds \(s^-(H)\) from above, and an exact sum-of-squares identity proves that bound is at most \(3D/4\), without a density restriction.

For \(KG(9,2)\), greedily choose four disjoint heaviest-available pairs. Let \(b\) be the total weight on nonchosen pairs avoiding the unmatched point. Exact quadratic bounds cover \(b/n\le 1/43\). Rationally checked LP certificates cover the remaining intervals \([1/43,2/51]\), \([2/51,1/8]\), and \([1/8,1]\). No weight interval remains open in the specified density range.

An explicit near-equality trend comes from the cyclic cell weights
\[
(t^3,t^2,t^2,t^3,1,t^3+t^2,1,t^3+t^2,1),\qquad t\ge2,
\]
on \(\overline{C_9}\). Here
\[
D=2t^4+6t^3+2t^2+\tfrac34,\qquad
\left(\frac{t^3}{t+1}\right)^2\le s^-(H)\le t^4+4t^2+7.
\]
Thus \(D/n^2\to0\), but \(s^-(H)/D\to1/2\), below the proposed \(3/4\).

**Consequence for (3):** When the blow-up has \(\omega=4\), rank-one interlacing for \(A=J-H\) gives \(s^+(A)\le\rho(A)^2+s^-(H)\). The spectral Turán bound gives \(\rho(A)^2\le(3/4)(2m)\), so the certificate yields \(s^+(A)\le9n^2/16\). Below the density cutoff this follows directly from \(s^+(A)\le2m\). Hence neither core can produce a clique-number-four counterexample to (3).
