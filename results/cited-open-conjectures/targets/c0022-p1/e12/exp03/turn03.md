REPORT:

**No counterexample. Every trace-code quotient in the proposed family fails distance-regularity**, including those where both geodesic-averaged margins are positive. The obstruction already appears at distance two.

Write \(q=2^s\), \(N=q-1\), with \(s\) a positive multiple of four. The exact MacWilliams transform gives no dual words of weights \(1\) through \(4\) and exactly
\[
M=\frac{N(q-4)^2}{120}
\]
of weight \(5\). These weight-five characters span the \(\theta_1=N-10\) eigenspace. The primal minimum weight is \(q/2-\sqrt q\ge4\), so every two-coordinate mask is at graph distance two from zero.

Let \(\lambda_{xy}\) count weight-five supports containing coordinates \(x,y\). Multiplication by field elements is transitive on coordinates, so each coordinate lies in \(\rho=5M/N\) supports. The normalized \(\theta_1\)-projector entry at the mask \(\{x,y\}\) is therefore \(1-4(\rho-\lambda_{xy})/M\). In a distance-regular graph this entry would equal the same \(u_2(\theta_1)\) for every pair. But the required common incidence count is not an integer:
\[
\frac{10M}{\binom N2}=\frac{(q-4)^2}{6(q-2)},\qquad
(q-4)^2=(q-2)(q-6)+4.
\]
Integrality would force \(q-2\mid4\), impossible for \(q\ge16\).

**Explicit check at \(s=8\).** In the polynomial-bit representation modulo `0x11d`, enumeration of all \(134946\) weight-five supports gives \(\lambda_{1,2}=44\) and \(\lambda_{1,30}=36\). The corresponding distance-two projector entries are \(62269/67473\) and \(6917/7497\), respectively.

The predicted spectral trend is real: at \(s=8\), the all-ones coset has distance \(L=111\), and the exact scaled margins are
\[
(LG_L,LG_{L-1})=
\left(\frac{14672822}{45769185},\frac{3768077}{27214110}\right).
\]
Both are positive for every tested-family parameter \(s\ge8\), by symbolic bounds, and tend to \(1\) and \(1/2\), respectively. They are geodesic averages, not the shell scores in (2). Thus this family is ruled out for every parameter; it does not refute the endpoint conjecture.
