REPORT:

**No eight-vertex lobe works.** The four-copy construction cannot give a \(k=3\) counterexample. Of 202,221 degree-and-forest completions tested, 128,673 had a strongly connected lobe and passed all 510 local boundary inequalities. Every one retained removable internal arcs:

| Removable arcs per lobe | Normalized completions |
|---:|---:|
| 5 | 1,302 |
| 6 | 55,629 |
| 7 | 71,742 |

The search was exhaustive for potential counterexamples. Let \(x,y\) count lobe vertices of augmented outdegree three and indegree three, respectively, \(p=8-x-y\), and \(q\) count arcs from the first class to the second. For a minimal candidate, the number \(h\) of heavy arcs per copy, including attachments, satisfies
\[
3+\max(x,y)+4p+q\le h\le 8+p.
\]
The lower bound counts degrees. For the upper bound, identifying the gate-side vertices in one copy’s heavy split graph must leave a forest: a path between two distinct gate sides would form a cycle with its duplicate in another copy. These bounds and strong connectivity of the lobe force \((x,y,p,q)=(4,4,0,1)\). Fixing the sole crossing arc leaves 46 terminal-set profiles after relabeling and reversal. Gate pairing does not affect the local bounds.

**Closest case, independently replayed:** use entries \((0,1,2)\), exits \((0,4,5)\), and adjacency row masks \((24,172,226,112,9,17,153,102)\), with bit \(j\) denoting an arc to \(j\). The 35-vertex expansion passed all **631** vertex-deletion tests and had no \((3,3)\) vertex. But only **104 of 124 arcs** were critical. The removable arcs were exactly \(1\to5,\ 2\to5,\ 6\to3,\ 6\to4,\ 7\to5\) in each copy. All 24 attachments were critical, witnessed by deleting the other two gates.

Thus the obstruction in this family is internal arc minimality, not connectivity or gate degree. The general higher-\(k\) question is unresolved by this computation.
