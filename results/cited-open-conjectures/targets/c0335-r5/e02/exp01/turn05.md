REPORT:

No counterexample was found. Both steps of the majorization argument passed exact tests. Together they certify that the complete tree is the **unique minimizer up to isomorphism for every \(4\le n\le18\)**. The argument remains promising, but neither step was established for arbitrary order.

- **Fixed degree sequence:** Among all 205,001 nonisomorphic trees of orders 4–18, there were 913 greedy realizations. Every one of the other 204,088 trees had strictly larger distance spectral radius than the greedy tree with its own degree sequence.
- **Majorization:** All 214,446 concentrating one-unit transfers between greedy degree sequences of orders 4–32 strictly **decreased** the radius. A further 421,047 fixed-maximum transfers did likewise: \(\Delta=3\) through \(n=320\), \(\Delta=4\) through \(n=112\), and \(\Delta=5\) for \(n=33\)–70, 96, and 128. No comparison was unresolved.

**Exact certificate beyond the paper’s range.** Fill a tree through depth \(h\) with three children at the root and two at every subsequent internal vertex. Give the first \(2^h-1\) vertices at depth \(h\), in breadth-first order, two new leaves each; this is \(C\). Move one leaf from the last such parent to the next parent to obtain \(R\). At \(h=6\), both have \(n=316\) and maximum degree 3. Taking \(x=D^4\mathbf1\) separately for each tree, the upper and lower component ratios of \(Dx/x\) give
\[
\rho(C)\le \frac{315795473978430305}{95575009223689}
<\frac{275033131394865049}{83238122126833}\le\rho(R).
\]
At \(h=24\), the same transfer gave \(0<\rho(R)-\rho(C)<5\cdot10^{-8}\): a much smaller gap, not a reversal.

**What remains unproved:** The complete tree’s sorted degree-minus-one sequence has first-\(k\) sum \(\min\{k(\Delta-1),n-2\}\), so it majorizes every admissible sequence. The missing part is spectral. For the ordinary shortest-path distance matrix, the supplied paper attributes \(\rho(C)\le\rho(T)\) to Wei [22] for \(\Delta+1\le n\le2\Delta\), and states it in Theorem 1 for \(\Delta\ge3,\ 2\Delta+1\le n\le\Delta^2+1\). The broom result in [1] is an **upper** bound on \(\rho(T)\), not the needed lower bound. Neither general implication is stated in the supplied text; the cited full texts were not independently available offline.
