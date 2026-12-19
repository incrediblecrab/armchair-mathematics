REPORT:

**There is no counterexample at \(k=3,n=9\).** Minimality requires all eight heavy arcs to have private cuts. Among the 14,300,190 strongly 3-connected completions, **none had more than one**. Together with the reported order-8 exclusion, this raises the minimum possible order of a \(k=3\) counterexample to 10. It does not settle the higher-\(k\) analogue.

| Outcome | Fixed-matching labeled completions |
|---|---:|
| Not strongly 3-connected | 2,255,991 |
| Strongly 3-connected, no private heavy arc | 14,279,004 |
| Strongly 3-connected, exactly one private heavy arc | 21,186 |
| Strongly 3-connected, two or more private heavy arcs | 0 |
| **Total** | **16,556,181** |

The search covered all 93,312 light graphs using 7,924 symmetry representatives. For each, it tested every degree-compatible eight-arc heavy set \(H\), including non-trees. Strong 3-connectivity required \(H\) to hit every light-uncovered cut; an arc \(e\) counted as critical only when some cut met \(H\) in exactly \(\{e\}\). Removing strict supersets from the cut family preserves this test: if a cut is hit only by \(e\), any inclusion-minimal cut mask it contains must also be hit only by \(e\).

The exclusion covers the whole order. Up to reversal, the only other degree partition is \((|X|,|Y|,p)=(4,4,1)\). There \(32\le |A|=24+h-q\) and the heavy-forest bound gives \(h\le9\), so there is at most one \(X\to Y\) arc. Deleting the high-high vertex and, if needed, one endpoint of that arc blocks every path from the surviving \(X\) to the surviving \(Y\). In the searched \((4,5,0)\) case, \(h-q\ge5\) and \(h\le8\); strong 3-connectivity requires three forward arcs with disjoint endpoints, forcing \(q=3,h=8\). Fixing that matching therefore loses no candidate.

An independently checked maximizer has out-neighborhoods, in vertex order \(0,\ldots,8\), encoded by the digit strings `124, 025, 016, 012, 5678, 3478, 3457, 0368, 0123`. All 46 deletions of at most two vertices preserve strong connectivity. Exactly 25 of its 32 arcs are critical: the 24 light arcs and \(7\to0\), whose private cut is \(P=\{4,5,6,7\}, S=\{3,8\}, Q=\{0,1,2\}\). The other seven heavy arcs are individually dispensable.
