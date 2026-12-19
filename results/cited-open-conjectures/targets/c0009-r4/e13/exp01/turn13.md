REPORT: No counterexample was found at \((a,b,N)=(10,5,40)\). The endpoint and degree budgets rule out at least **2,927 of 3,930** cases \((s,L,R)\) up to reflection. At most **1,003** remain open. No full coloring produced the required certificate \((I,R,C)=(0,0,0)\).

The strongest pruning occurred when the \(h\) blue edges inside the endpoint blocks used the entire peeling slack, \(h=s\):

| Tight case \(h=s\) | Mask pairs up to reflection | Certified exclusions, at least | Still open, at most |
|---:|---:|---:|---:|
| 0 | 1 | 0 | 1 |
| 1 | 10 | 0 | 10 |
| 2 | 100 | 32 | 68 |
| 3 | 570 | 467 | 103 |
| 4 | 2,445 | 2,243 | 202 |
| **All \(h<s\)** | **804** | **185** | **619** |

The width-14 ordered endpoint projection gave 2,925 exclusions. A separate projection excluded two explicitly nonoverlapping cases, \((s,L,R)=(2,0,5),(2,0,6)\). Mask bits index the pairs of \(\{0,\ldots,4\}\) in lexicographic order, reading each block from the outside inward.

One exclusion is directly checkable: at \((4,0,17)\), every blue degree is 25, and the right block’s only blue edges are \(0\!-\!1\) and \(1\!-\!2\) in local coordinates. Vertices 0 and 2 each need 24 blue neighbors among the 35 outsiders, so they share at least 13. A blue edge between any two of those common neighbors completes a monotone blue five-cycle through \(0,1,2\). Otherwise the 13 form a red clique and contain a red alternating ten-vertex path.

All nine runs of the **full** 40-vertex model timed out at 18 seconds each; none is counted as an exclusion. The endpoint split is effective for pruning tight masks, but a satisfiable endpoint projection is not a coloring of \(K_{40}\). The degree-25 hypothesis remains open, and these computations do not refute Conjecture 4.7.
