REPORT:

No counterexample: **every minimally strongly 4-connected one-vertex extension of the 16 sampled cores has at least 11 vertices of indegree and outdegree 4**. This excludes all extensions of those cores, not extensions of unsampled cores.

For each core, I computed the source and sink SCCs for all 697 deletion sets of size at most three and tested all 65,536 neighborhood masks on each side. Minimality requires each contact arc at \(z\) to be the only contact in some source or sink SCC, so enumerating inclusion-minimal hitting sets is exhaustive. Fifteen cores gave one neighborhood pair each; seed 8 gave two. Of the 17 pairs, **zero passed the degree test**: the counts with 11, 12, 13, and 14 vertices of degree pair \((4,4)\) were 10, 5, 1, and 1, respectively. All 15 pairs outside seed 8 made every old arc critical as well. The obstruction was the degree condition, not a shortage of critical arcs.

A closest example is seed 1. Its 17 outgoing adjacency masks, in vertex order \(0,\ldots,16\), are hexadecimal with bit \(v\) denoting head \(v\):
```text
0004e 10130 001a1 000a5 101a0 100d0 11880 11c00 11050 11120 0c208 0e402 06602 0028a 0a811 00264 0ec0d
```
A direct check found it strong after all 834 vertex deletions of size at most three and found a separating deletion set for each of its 75 arcs individually removed. It is therefore minimally strongly 4-connected, but vertices \(0,1,2,3,4,6,8,9,10,13,15\) all have degree pair \((4,4)\). The general \(k\ge3\) question remains unresolved.
