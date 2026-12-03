REPORT:

**No counterexample exists among the 1,009,152 specified assignments.** Of these, 5,248 passed the necessary heavy-arc forest test, and 5,152 of those were strongly 3-connected. Every one had at least ten removable heavy arcs. This rules out the proposed construction, not the general \(k\ge3\) conjecture; it does not challenge the \(k=2\) theorem.

| Cycle words | Forest survivors | Strongly 3-connected | Removable heavy arcs / total heavy arcs: assignment count |
|---|---:|---:|---|
| `012, 0102, 01212` | 640 | 544 | 10/11: 64; 11/11: 480 |
| `012, 01323, W`, for each of `01230123`, `01230132`, `01021323` | 1,536 each | 1,536 each | 12/12: 512; 14/14: 1,024, per word |

The counts use cuts in the **same orientation**. For every deletion set \(S\) of size at most two—79 sets at order 12 and 137 at order 16—the computation checked for cuts with zero or one outgoing arc in \(D-S\). Zero detects failure of strong connectivity; a unique outgoing arc witnesses its criticality. No external heavy arc was critical in any strongly 3-connected forest survivor.

A reproducible example attaining the minimum of ten uses `012, 0102, 01212`. Number the occurrences \(0,\ldots,11\) from left to right. The tournament orders are \((0,7,5,3)\), \((1,10,8,4)\), and \((11,2,6,9)\): orient every pair forward except the first–last pair, which points backward. This graph passed **79/79** deletion checks. Its sole critical heavy arc is \(10\to4\): after deleting \(\{8,11\}\), it is the only arc leaving \(\{9,10\}\). By contrast, \(10\to8\) has three internally disjoint replacements in that same graph: \(10\to9\to8\), \(10\to4\to1\to8\), and \(10\to11\to7\to8\). Deleting it preserves strong 3-connectivity but gives both endpoints degree pair \((3,3)\).
