REPORT:
**The four-edge low–low matching layout is ruled out.** At \(k=3\) and \((r,s,p,\ell,h)=(7,7,0,4,11)\), all 1,981 bipartition-preserving forest classes were excluded, including forests with isolates. There were zero timeouts. An independent labeled count agreed: 10,930,062,696 forests.

| First obstruction | Classes excluded | Remaining |
|---|---:|---:|
| A high vertex has no available mixed matching edge | 369 | 1,612 |
| A component exceeds its witness capacity | 815 | 797 |
| Component leaf budgets, testing witness-side sizes through 3 | 789 | 8 |
| Component leaf budgets, extending the test to size 4 | 8 | 0 |

The decisive constraint is **simultaneous**. Every high vertex has nine nonneighbors in \(I+A\). A witness \(X\times W\) spends \((|W|-1)+(|X|-1)=10\) nonneighbors across its two endpoints. Witnesses at a shared endpoint spend disjoint sets there, so a tree component on \(t\) vertices can leave only \(9t-10(t-1)=10-t\) units unused.

For a high row leaf, put \(q=|X|\). That leaf alone leaves \(q-2\) units unused. The \(q+2\) columns outside \(W\) must include its four low neighbors. For \(q\le4\), this leaves at most two high columns, so none of the other \(q-1\) rows in \(X\) can be low: every low row needs at least three high neighbors. The screen counted how many high rows could fit, allowing all low-column choices but not identical full supports for rows sharing a heavy neighbor. Such twins would turn a singleton witness into a forbidden zero rectangle by adding the twin and dropping the common column; a one-column witness is impossible because that column has degree five. The transposed test applies to column leaves.

In every remaining forest, the resulting leaf lower bounds exceeded some component’s budget. No forest therefore reached contraction or needed the 106 deletion checks. This excludes the specified layout, not the general \(k\ge3\) degree analogue.
