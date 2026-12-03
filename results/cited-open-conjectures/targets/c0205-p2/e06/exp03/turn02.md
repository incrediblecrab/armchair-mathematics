REPORT:

**No counterexample exists in the three proposed \(k=4\), order-18 layouts.** Of 786,432 labeled length assignments, 8,160 passed the interval expansion test. Every one forced two distinct matching edges in the same row.

| Extra starts | Missing starts | Assignments | Passed expansion | Disjoint forced edges | Extended to allowed perfect matching |
|---|---|---:|---:|---:|---:|
| 0 | 6 | 262,144 | 6,144 | 0 | 0 |
| 0, 8 | 4, 13 | 262,144 | 1,152 | 0 | 0 |
| 0, 6, 13 | 3, 10, 16 | 262,144 | 864 | 0 | 0 |

**Certificate.** In layouts 1 and 2, take the longer row \(x\) at start 0 and columns \(0,1\); in layout 3, use start 6 and columns \(8,9\). Break length ties arbitrarily and call the other row \(z\). Both columns belong to \(N(z)\subseteq N(x)\), and each has degree at least six even before any row is lengthened.

For either column \(y\), suppose \(xy\) were a critical nonmatching edge. Its sole-crossing cut would give a rectangle \(X\times Y\) containing only \(xy\), with \(|X|+|Y|=18-4+1=15\). If \(Y=\{y\}\), only four rows lie outside \(X\), so \(y\) has degree at most five. Otherwise \(z\notin X\), since \(zy\) is present, and \((X\cup\{z\})\times(Y\setminus\{y\})\) is a zero rectangle with the same size sum. After matching contraction its sides are disjoint, so deleting the remaining three vertices leaves no arc from the first side to the second, contradicting strong 4-connectivity. Thus both indicated cells of \(x\) would have to be matching edges, which is impossible.

No contraction reached the 988 deletion checks. This rules out the three specified layouts, not other order-18 digraphs or the higher-\(k\) degree analogue.
