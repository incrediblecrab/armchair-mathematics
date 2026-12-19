REPORT:

**The eight-direction hypothesis holds exhaustively at \(n=14\).** Every 29-set in \(C_{14}^2\) has a projected 14-term zero sum with slack at least six. Consequently \(g(C_{14}^2)=29\): there is no counterexample at \(n=14\). This does not settle the conjecture for every \(n\).

The exhaustive reduction uses a pair count. If the four parity fibers have sizes \(n_a\), every pair in the same fiber determines exactly one of the eight \(\mathbb F_7\)-directions. Thus some direction has \(\sum_q\binom{c_q}{2}\ge\left\lceil\sum_a\binom{n_a}{2}/8\right\rceil\). Across all 270 sorted parity profiles, the computation certified **every** capacity shape meeting this bound, not just one direction per sampled set:

| Certificate | Capacity shapes covered |
|---|---:|
| Dominance cuts on five or six occupied cells | 3,023 |
| Slack and projected-sum bounds valid for every cell labeling | 3,514,241 |
| Exact projected-sum DP over the remaining labelings | 353 |
| **Total** | **3,517,617** |

The last 353 shapes had seven to nine occupied cells. The DP joined pairs of parity fibers, requiring 14 selected points, all four selection counts of the same parity, opposite projected \(\mathbb F_7\) sums, and combined slack at least six. It covered all **11,203,409** assignments after one common affine normalization; none survived the 920 join cuts. The dominance cuts, shape tables, and join masks were retained in the three replay artifacts printed above.

For each successful selection of counts, the restricted-sum bound and Cauchy–Davenport give all seven lifts of its projected sum, so an actual 14-element subset sums to zero. The matching lower bound is explicit: \(C_{14}\times\{0,1\}\) has 28 points, and a 14-subset either has nonzero height sum or is a full row with horizontal sum \(91\equiv7\pmod{14}\).
