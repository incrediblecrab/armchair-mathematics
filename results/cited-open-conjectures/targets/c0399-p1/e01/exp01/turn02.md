REPORT: No counterexample was found for the diagonal fold of \(D_6\times A_5\). Across all 16 sign patterns on the four fixed vertices, 130,976 of 131,072 integer labelings were generic; the other 96 were discarded for ties. The four fixed-vertex red counts took 19 distinct ordered values, but **their sum was 40 in every generic run**. Each run had 300 reds upstairs and \((300+40)/2=170=10\cdot17\) reds after folding.

One reproducible generic example has the following orbit labels. Use the chain \(1-2-3-4\) with tips \(5,6\) attached to \(4\). Rows \(i=1,\ldots,4\) list labels for \(j=1,2,3\); row \(i=5\) lists \(j=1,\ldots,5\). Copy each label to its diagonal mate. Take \((1,1)\) black and mutate black first.
```text
i=1:    283    8878   -996412
i=2:    -30    8731  -1002636
i=3:   2553   -4182  -1005433
i=4:   9419    -145   -992611
i=5:  -6822    4858     -1592    8100    3168
```
An independent integer replay of (2.2) on the 17 orbits gave fixed counts \((6,10,12,12)\) at \((1,3),\ldots,(4,3)\), with minimum absolute comparison gap **956** over all 272 folded mutations. The final state was exactly the displayed initial state, with first return at round 16. The fixed-subtotal hypothesis looks unpromising as a route to a counterexample; the scan supports \(F=40\) but does not prove it for every generic labeling.
