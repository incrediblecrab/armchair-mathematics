REPORT:
No counterexample was found. At \(k=-1\), the full dominance intervals for \(4\le r\le16\) contained **106,345 targets**. From degree zero through the symmetry midpoint, their normalized Schur coefficients had **0 negative, 60,565,679 zero, and 1,353,049 positive** entries. Every computed polynomial was symmetric and had no internal support gaps. Rank 17 was not completed and is not counted.

The Weyl-denominator recurrence used exact Laurent-polynomial division and retained nonidentity permutations with their signs. At \(r=4\), the independent skew-Schur recurrence matched all eight target polynomials. In particular, for \(\rho=(4,3,2,1)\) and bottom target \(\lambda=(3,2,2,2,1)\), both gave
\[
f_\lambda(q)=q^6(1+11q+51q^2+121q^3+160q^4+121q^5+51q^6+11q^7+q^8).
\]

For every tested \(r\), the bottom target had support exactly \([A-(2r-4),\,A+(2r-4)]\), where \(A=\binom{r+1}{3}\), with both endpoint coefficients equal to one. At \(r=16\), this was \([652,708]\), with \([q^{680}]f_\lambda=8{,}552{,}753{,}200{,}382{,}234{,}649{,}872\). The longer block does introduce signed cancellation, but it looks unpromising as a source of counterexamples. This finite test supports Wilson’s conjecture without settling it.
