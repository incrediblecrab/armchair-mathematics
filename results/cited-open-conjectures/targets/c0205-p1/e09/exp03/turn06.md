REPORT:

**No counterexample.** Across 22,624 strongly 3-connected split histories, every final graph had a removable bypass, and no inherited arc was removable. The minimum was **six removable bypasses** from an order-16 parent and **seven** from an order-17 parent.

The original seeded sweep produced no eligible parent: among 64 minimal parents at each order, the fewest \((3,3)\) vertices were nine at order 16 and ten at order 17. Changing the deletion order produced eligible parents. The counts below are **strong split histories / loopless, collision-free split histories**, not counts of distinct graphs.

| Parent search | Order 16 | Order 17 | Minimum removable, respectively |
|---|---:|---:|---:|
| Two-group deletion priority | 7,058 / 7,506 | 10,784 / 12,870 | 10, 10 |
| Ring-of-blocks deletion priority | 288 / 288 | 216 / 264 | 7, 7 |
| Single degree-preserving switches of the best parents | 900 / 900 | 1,488 / 1,686 | 7, 7 |
| Add one arc to a best parent, then minimize | 1,170 / 1,566 | 720 / 816 | 6, 7 |

**Reproducible closest miss.** Exactly 432 histories attained six. One final graph has outgoing row masks `(0,2564,16530,0,16932,8576,3360,8288,9792,18434,450,530,0,1184,10260,0)`, indexed from 0, with bit \(v\) denoting head \(v\). Omit the split labels \(0,3,12,15\). Vertices \(2,4,6,8,10,14\) have \((d^-,d^+)=(3,4)\); the other six have \((4,3)\).

This graph passed **79/79** strong-connectivity checks: one empty deletion, 12 singleton deletions, and 66 pair deletions. Repeating the checks after each individual arc deletion found 36 critical arcs and exactly six removable ones:
\[
2\to1,\quad 4\to9,\quad 6\to5,\quad 8\to13,\quad 10\to7,\quad 14\to11.
\]
For example, after deleting \(2\to1\), three replacement paths have disjoint interiors: \(2\to4\to9\to1\), \(2\to14\to11\to1\), and \(2\to7\to6\to10\to1\).

Splitting preserved inherited criticality throughout this search; **making the bypasses critical was the obstacle**. In the closest miss, deleting *any* removable arc immediately creates two \((3,3)\) vertices. The tested families therefore look unpromising, but they neither prove the \(k=3\) extension nor challenge the quoted \(k=2\) theorem.
