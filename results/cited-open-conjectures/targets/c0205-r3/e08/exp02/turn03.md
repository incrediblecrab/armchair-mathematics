REPORT:

The prescribed order-14 involution family contains **no counterexample**. Among its 4,570,329,600 strongly 3-connected labeled completions, **none had even one critical heavy orbit**; minimality requires all five. Every strong completion had exactly 39 critical arcs and 10 removable arcs.

The exhaustive search covered 22,050 degree-compatible labeled heavy forests, reduced by symmetry to 423 representatives. They yielded 8,986,011,384 labeled completions; 4,415,681,784 failed strong 3-connectivity. For each of the 106 deletion sets \(S\), the cut test checked partitions of the surviving vertices into nonempty shores \(U,W\). An empty crossing \(U\to W\) certified failure of connectivity; a crossing consisting of **one arc**, not its whole orbit, certified criticality in a strong completion.

For a reproducible example, number \(A\) by 0–6 and \(B\) by 7–13. The outgoing row masks, with bit \(v\) denoting head \(v\), are `[134,280,536,97,97,74,52,3078,4137,8273,4482,8836,11520,7680]`. This graph passed all 106 deletion checks. Its heavy arc \(7\to1\) is removable: the bypasses \(7\to10\to1\), \(7\to2\to3\to5\to1\), and \(7\to11\to9\to0\to1\) have pairwise disjoint interiors, so deleting any two other vertices leaves a bypass intact.

This excludes the specified family, not the general \(k=3\) analogue.
