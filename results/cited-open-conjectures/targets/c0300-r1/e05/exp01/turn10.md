REPORT:
**No counterexample was found.** A pentagon cap can raise \(\chi_f\) from \(5/2\) to exactly \(8/3\), but no tested cap raised it above \(8/3\). The hypothesis is ruled out for every connected patch \(H\) of order at least 11 admitting a homomorphism to \(C_5\), with five distinct cofacial ports in cap order. This supports the fractional conjecture without proving it for arbitrary patches.

| Exact search | Result |
|---|---|
| Connected 11-vertex patches, requiring minimum degree at least two after capping | 16,852 cap orbits; six attained \(8/3\), none exceeded it |
| Connected patches of orders 11–16 containing the sharp eight-vertex block | All 18,294 cap orbits had \(\chi_f=8/3\) |
| Bipartite patches, arbitrary order | Every noncrossing cap had \(\chi_f\le 13/5\) |

**Why the \(C_5\) exclusion holds at unbounded order.** Keeping the ports distinct and identifying other vertices by their \(C_5\) colors gave 45 port-color patterns and 2,879 target graphs. An independent-set law on a target pulls back to the original graph with the same vertex marginals. Ten targets exceeded \(8/3\), so those ten did **not** certify their patches. Refining them by which ports actually share a neighbor, how many incident edges that neighbor has left, and which face those edges can occupy resolved every case. The largest initial value, \(14/5\), was a consequence of identifying vertices, not a counterexample.

**Rebuildable sharp cap.** Take the cycle \(0-1-2-3-4-0\) and add paths \(4-5-6-0\), \(6-7-8-1\), and \(8-9-10-2\). Attach the cycle \(11-12-13-14-15-11\) to ports \((3,5,7,9,10)\), respectively. The resulting graph is planar, triangle-free, and cubic. The patch has \(\chi_f(H)=5/2\). On the capped graph, unit weights give \(W=16\) and the eleven branch optima
\[
(5;\ 6,5,6,6,6;\ 6,6,6,6,6),
\]
in order: empty, the five singletons in cap order, then pairs \(\{i,i+2\}\) in cyclic cap indices. Thus \(A=6\) and \(8A=3W=48\): equality, not violation.

For the matching upper certificate, choose uniformly from the independent-set masks `10533, 11600, 18772, 21578, 21650, 33445, 37513, 41514`, with bit \(v\) denoting vertex \(v\). Every vertex occurs exactly three times. This certifies marginal \(3/8\) simultaneously at all 16 vertices, so **no nonuniform choice of weights can turn this sharp cap into a counterexample**.
