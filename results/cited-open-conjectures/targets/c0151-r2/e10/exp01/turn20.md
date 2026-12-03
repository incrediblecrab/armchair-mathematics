REPORT:

No counterexample was found. For \(K_5\)-free templates containing a \(K_4\) and admitting neither budget partition, the exact computation rules out a violation of (3) in two ranges: **all positive bag sizes on at most 10 types**, and **all assignments of up to three distinct positive bag sizes on 11 types**, with no bound on their ratios.

The edge search enforced both coloring obstructions. Up to isomorphism, it found 1 saturated feasible template on 9 types, 6 on 10, and 83 on 11. Of the 83, 32 have twins and inherit the smaller-template bounds. For the other 51, all \(51\cdot171006=8{,}721{,}306\) three-level weight cones were certified. The bounds cover feasible edge deletions as well: for a rational PSD correction, the computation used the worse squared residual for keeping or deleting each optional edge. It did not assume \(s^+\) is edge-monotone.

**Sharp near miss.** On vertices \(0,\ldots,10\), use edge mask `0x7e2d7dc76eeeef`, with bit 0 first in lexicographic order of pairs. Give vertices \(0,1,2,3,7,8,9,10\) independent bags of size \(k\), and the other three size 1. This gives \(\omega=4\) and \(n=8k+3\). The quotient \(A_{\rm type}\operatorname{diag}(w)\) has characteristic polynomial
\[
x^2\bigl(x^3+(2k+1)x^2-3k^2\bigr)^2
   \bigl(x^3-(4k+2)x^2-12k^2x+24k^2\bigr).
\]
At \(k=64\), rational root isolation gives
\[
\frac{559558752}{10^9}<\frac{s^+}{515^2}
<\frac{559558753}{10^9}<\frac9{16}.
\]
This is the exhaustive maximum for admissible 11-type templates with bags in \(\{1,64\}\). The family also attains the sharp first-order approach over that binary-weight search:
\[
\lim_{k\to\infty}k\left(\frac9{16}-\frac{s^+}{(8k+3)^2}\right)=\frac3{16}.
\]
Thus arbitrarily small normalized slack here reflects approach to equality **from below**, not a crossing.

Separate constrained searches reached 42 types without a violation. The evidence favors (3); unrestricted weights on 11 twin-free types and the general larger-template case remain unresolved.
