REPORT:

**No counterexample among the 384 gadgets tested.** The best gadget had five interior \((3,3)\) vertices. Gluing four copies produced a minimally strongly 3-connected digraph, but all 20 copies of those five vertices remained \((3,3)\).

| Interior vertices | Best score, terminal contacts first | Best score, unrestricted | Seed attaining overall best for size |
|---:|---:|---:|---:|
| 10 | 5 | 6 | 40 |
| 12 | 7 | 8 | 64 |
| 14 | 7 | 10 | 28 |

At each size, 64 orders used terminal contacts first and 64 were unrestricted. Every closure passed forward and reverse reachability after every deletion of at most two vertices, and every surviving non-clique arc had a verified sole-crossing cut. Trying terminal contacts first improved the minimum at all three sizes, but increasing the interior size did not bring the score closer to zero. **These greedy orders look unpromising; the gluing hypothesis itself is not excluded.**

**Best gadget, reproducible from scratch:** label the terminals \(0,1,2\) and the interior \(3,\ldots,12\). The closure’s outgoing row masks, with bit \(v\) denoting head \(v\), are `[2054,261,4099,2068,3080,4672,657,5216,2120,2096,392,776,1186]`. The interior \((d^-,d^+)\) pairs in label order are `[(4,3),(3,3),(3,3),(3,4),(3,4),(3,3),(3,3),(3,3),(5,3),(3,4)]`.

Remove the six terminal-clique arcs and identify corresponding terminals across four copies. The resulting **43-vertex, 144-arc** digraph passed all **947** vertex-deletion checks and had a verified sole-crossing cut for **each of its 144 arcs**. Every terminal had degree pair \((4,4)\); the obstruction was exactly vertices \(4,5,8,9,10\) in each copy.
