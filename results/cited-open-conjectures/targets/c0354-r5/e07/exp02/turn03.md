REPORT:

No counterexample. Across all **39** specified parents, the largest \((2,2)\)-lift has **1,936** members, **110 below** the optimal product size \(22\cdot93=2,046\). The proposed \(1,166\)-trace parent has exact lift optimum **1,552**.

Each entry lists the exact optima \(2|H|-\nu\) in order of increasing overlap \(d=|X\cap Y|\), starting at \(\max(1,|X|+|Y|-13)\). In every row and column choice, increasing the overlap strictly reduced the optimum.

| \(\lvert X\rvert\) | \(\lvert Y\rvert=6\) | \(\lvert Y\rvert=8\) | \(\lvert Y\rvert=10\) |
|---:|---|---|---|
| 3 | 1408, 832, 384 | 1488, 1040, 640 | 1552, 1188, 824 |
| 5 | 1760, 1280, 960, 384, 0 | 1860, 1440, 1104, 672, 320 | 1552, 1212, 880, 560 |
| 7 | **1936**, 1536, 1312, 864, 640, 0 | 1696, 1468, 1080, 800, 320, 0 | 1234, 940, 580, 280 |

**Certificate for the proposed parent.** For \((|X|,|Y|,d)=(5,10,2)\), the 334 traces with more than three points in \(X\) are isolated in the conflict graph. Classify the remaining traces by \(i=|S\cap X\cap Y|\): classes \(0,1,2\) have sizes \(163,558,111\). A conflict requires \(i+j\in\{2,3\}\), so left classes \(1,2\) and right class \(2\) cover every edge at cost \(558+111+111=780\).

A matching of the same size is certified by sending weights \(111,558,111\) across class pairs \((0,2),(1,1),(2,0)\), respectively. To realize each weight fractionally, choose the two \(X\)-parts uniformly among pairs of the specified classes with exactly one common point. On \(Y\setminus X\), independently draw each rank with its capped binomial distribution, then choose a uniform disjoint pair of those ranks; their sum is at most six on eight points. Both trace marginals are uniform in their classes, so no vertex receives weight above one. Bipartite matching integrality gives \(\nu=780\). The optimum \(2(1166)-780=1552\) is attained by doubling the isolated traces and class \(0\), keeping class \(1\) only with the new bit, and dropping class \(2\).

The unique best parameter triple was \((7,6,1)\), and **even its best size is attained by a product**: take at least four points of \(X\setminus Y\), at most two of \(Y\), and leave the other two coordinates free. This gives \(22\cdot22\cdot4=1936\). The one-coordinate lift hypothesis is therefore ruled out for the tested parents, not for arbitrary parents or the conjecture as a whole.
