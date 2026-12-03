REPORT: **No counterexample exists in the specified block rings.** After excluding vertices of degree pair \((k,k)\), every strongly \(k\)-connected ring had at least **2 dispensable internal arcs per block for \(k=2\)** and **5 per block for \(k=3\)**. Both bounds are attained. Here “dispensable” means that deleting the arc preserves strong \(k\)-connectivity.

| \(k\) | Blocks | Degree-admissible rings | Strongly \(k\)-connected | Minimum dispensable arcs | Rings attaining minimum |
|---:|---:|---:|---:|---:|---:|
| 2 | 2 | 12,340 | 11,492 | 4 | 16 |
| 2 | 3 | 118,568 | 108,776 | 6 | 32 |
| 3 | 2 | 3,985,092 | 3,698,892 | 10 | 37,584 |
| 3 | 3 | 160,647,624 | 146,401,992 | 15 | 272,160 |

The counts are for labeled rings with the first \(k\) labels fixed as exits. Each boundary injection was allowed to vary independently, including at the wraparound. I exhausted 784 internal matrices for \(k=2\) and 33,275 for \(k=3\). To account for all injections, I tested local cuts: after \(t\) local vertex deletions, a nonempty set with no internal arc leaving it can be trapped if it contains at most \(k-1-t\) exits, by deleting their matched heads. The dual test uses entries. To verify that these tests did not miss failures elsewhere in the ring, I checked that each surviving block has \(k-t\) entries that can **each** reach the same \(k-t\) exits. These sets connect across any boundary matching because the total damage is less than \(k\).

**Rebuildable \(k=3\) minimizer.** Label each block \(0,\ldots,4\). Its internal out-neighborhoods, in order, are \(\{1,2\},\{0,3\},\{0,3,4\},\{0,1,2,4\},\{0,1,2,3\}\). Send exits \(0,1,2\) to labels \(1,4,0\), respectively, in the next block. The \((d^-,d^+)\) pairs are \((5,3),(4,3),(3,4),(3,4),(3,4)\). Direct reachability checks over all 56 allowed vertex-deletion sets for two blocks and all 121 for three blocks found exactly the same five dispensable arcs in each block: \(2\to0,\ 3\to0,\ 3\to1,\ 4\to0,\ 4\to1\). Every boundary arc was critical.

The planted boundary witnesses work; **internal minimality is the obstruction**. This rules out the tested family, not a counterexample to the \(k=3\) extension in general.
