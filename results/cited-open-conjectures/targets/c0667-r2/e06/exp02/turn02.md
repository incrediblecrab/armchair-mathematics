REPORT:

**No counterexample on the grid.** Across all 16,920 asymmetric chains up to reversal (33,840 oriented tuples, orders 24–52), the minimum ratio to the best same-order comet gap satisfies
\[
605.045767314 < \min_T \frac{g(T)}{\min_k g(C(k,|T|-2k))} < 605.045767316.
\]

The unique closest chain up to reversal has order 24. Take the path \(0,1,\ldots,6\) and attach \(4,4,4,5\) private leaves at vertices \(0,1,5,6\), respectively. Its hub distances are \((1,4,1)\). The best order-24 comet is \(C(5,14)\), with exact gap certificates
\[
\begin{aligned}
1827178621468 &< 2^{44}g(T) < 1827178621470,\\
810648636753380436 &< 2^{72}g(C(5,14)) < 810648636753380438.
\end{aligned}
\]
Every other chain’s certified ratio exceeds \(681.97\).

For each chain, integer sign variations of the leading minors of the four-hub Schur matrix certified dyadic bounds on both top eigenvalues. The eliminated leaves and path interiors are positive definite in \(xI-A\) for \(x>2\), so the inertia counts all eigenvalues above each shift. Every legal comet parameter was compared by exact weighted-path inertia.

Lengthening the middle bridge did not improve competitiveness: the certified minimum ratio exceeded \(1{,}402\) at length 6, \(22{,}732\) at length 10, and \(23{,}993{,}454\) at length 18. This rules out the proposed mechanism on the specified grid, not outside it.
