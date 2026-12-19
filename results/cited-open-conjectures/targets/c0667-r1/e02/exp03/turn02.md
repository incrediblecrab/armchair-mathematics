REPORT:

**No counterexample: all 296 finite joins had certified gaps strictly larger than \(G_n\).** Even the closest join lost by a factor greater than 27. The smallest ratio on the shortlist increased at every tested order.

| \(n\) | Best comet, comparing all admissible \(k\) | \(z^2\) bin of closest join | Exact enclosure of smallest shortlisted \(g(T)/G_n\) |
|---:|---|---|---:|
| 27 | \(C(5,17)\) | \([7,8)\) | \([27.152015,27.152016]\) |
| 31 | \(C(6,19)\) | \([6,7)\) | \([96.044390,96.044391]\) |
| 35 | \(C(7,21)\) | \([5,6)\) | \([510.980137,510.980138]\) |
| 39 | \(C(7,25)\) | \([5,6)\) | \([3167.008721,3167.008722]\) |

All 715 eligible rooted heads had a decaying half-line energy. Exact algebraic comparison excluded 17 unequal-order pairs with identical energies, including the order-7/order-5 control. Selecting up to 16 pairs per bin by strictly positive detuning gave 74 pairs. The table ranks their **finite-tree gaps**, computed by the tree matching recurrence and rational isolation of the two largest adjacency eigenvalues.

**Closest join, reproducible:** Start with a nine-edge path with endpoints \(a,b\). At \(a\), attach one leaf and one vertex bearing six leaves. At \(b\), attach five leaves and a two-edge path whose far endpoint bears two new leaves. The resulting tree \(T\) has 27 vertices. Its exact gap certificate is
\[
\begin{aligned}
2^{96}g(T)&\in[46159836719394287081781741,\;46159836719394287081781743],\\
2^{96}G_{27}&\in[1700051968489530184666967,\;1700051968489530184666969].
\end{aligned}
\]

Near-resonance of unequal heads did not compensate for the comet’s smaller gap on this shortlist. That favors the conjecture within the tested family; it does not settle it for other trees.
