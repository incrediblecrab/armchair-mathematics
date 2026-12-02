REPORT:

No counterexample exists with \(\lambda_1\le 9\). The exact search covered all **92,378** containment pairs among the 512 strict partitions. In the targeted range of 16–45 cells, all **24,609** connected shapes had a strictly positive linear coefficient, and all **1,027** disconnected shapes had linear coefficient zero.

This rules out negative coefficients in **every degree**, not just degree one. Let \(Z_{\alpha,\beta}=\mathbf 1_{\mathrm{SD}_\alpha\subseteq\mathrm{SD}_\beta}\). The threshold ideals of a filling with entries \(0,\ldots,t-1\) give a multichain of \(t\) steps from \(\mu\) to \(\lambda\), so its counting polynomial is \((Z^t)_{\mu,\lambda}\). I computed
\[
L=\log Z=\sum_{k=1}^{45}\frac{(-1)^{k-1}}{k}(Z-I)^k
\]
using integer arithmetic after clearing denominators. Across the whole window, \(L\) was positive on all **62,230** nonempty connected pairs and zero on all **29,636** disconnected pairs and **512** diagonal pairs. All other entries are zero by noncontainment. Thus \([t^d]Z^t=L^d/d!\) is entrywise nonnegative for every \(d\).

The smallest connected linear coefficient decreased with outer width. Its minimum was **\(128/109395\)**, attained by the full 45-cell staircase \(\lambda=(9,8,7,6,5,4,3,2,1)\), \(\mu=\varnothing\), and independently verified by counting linear extensions by descents. The compact-shape hypothesis is ruled out in this window; the computation supports the conjecture but does not settle it for \(\lambda_1\ge 10\).
