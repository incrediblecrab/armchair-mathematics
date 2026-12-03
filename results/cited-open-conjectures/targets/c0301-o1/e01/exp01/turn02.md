REPORT:

No counterexample was found. For \(n=2,3\) and \(k=1,2,3,4\), all **103 boundary compositions** were tested, including **75 with at least two positive labels**. With \(M=2n+2k\), all **2,416 positive-degree coefficients** through degree \(2M\) matched the displayed product. All **1,208 comparisons** of independently extracted Euler exponents gave \(e_r=e_{r+M}\) for \(1\le r\le M\).

The partition counts came from scanning frequency columns with the prescribed boundary labels and checking each path when its rightmost column was reached. Appending \(2n-2\) zero columns ensured that paths extending past the degree cutoff were checked. The product was expanded separately using integer arithmetic.

For the fully mixed boundary \((k_0,k_1,k_2,k_3)=(1,1,1,1)\), \(M=14\). Both sides gave \([q^{14}]=1096\) and \([q^{28}]=72834\). The two Euler-exponent blocks extracted from the partition counts were identical:
\[
(e_1,\ldots,e_{14})=(e_{15},\ldots,e_{28})
=(2,1,2,2,0,3,0,3,0,2,2,1,2,0).
\]

The mixed-boundary discrepancy hypothesis fails throughout the tested range: there was neither a wrong first-block coefficient nor a failure of exponent repetition. This supports the explicit formula but does not prove it or Primc’s periodicity conjecture beyond these truncations.
