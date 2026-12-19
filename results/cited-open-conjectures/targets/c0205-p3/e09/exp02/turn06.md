REPORT:
**No counterexample identified.** The smallest observed defect \(|F\setminus M|\) was **8** for \((n,k)=(16,3)\) and **11** for \((18,4)\). These are exact minima over **all joint-free diagonals of the respective best matrices**, not lower bounds over all matrices of those orders.

| \((n,k)\) | Best defect: random deletion → structured deletion → local search | Intact \(D-S\) strong, \(|S|<k\) | Critical arcs | Removable arcs | Joints |
|---|---:|---:|---:|---:|---:|
| \((16,3)\) | 16 → 12 → 8 | 137/137 | 48 | 8 | 0 |
| \((18,4)\) | 23 → 14 → 11 | 988/988 | 71 | 11 | 0 |

**Changing the diagonal did not rescue either matrix.** The tight-subset scan found \(|F|=8\) and \(11\), respectively. Exact assignment showed that no joint-free perfect matching covered even one member of \(F\) in either matrix. Allowing joints raised the maximum coverage to five in each, but attaining five required at least five joints and still left removable arcs. The targeted search did find other matrices whose joint-free diagonals covered one or two members of \(F\); none improved the best defect.

**Rebuildable near misses.** In each pair below, \(B_u\) is a row bitmask and \(M_v\) is the column matched to vertex \(v\), indexed from zero. Include \(u\to v\) exactly when \(u\ne v\) and bit \(M_v\) of \(B_u\) is set.

```text
(16,3)
B = (16436,1062,32817,1609,102,14480,1099,12673,57856,4374,49792,51456,46,1113,14976,51968)
M = (4,1,0,10,5,7,6,8,9,12,15,14,2,3,13,11)

(18,4)
B = (157,47,163853,4111,94,63,2259,24080,6546,16320,91680,16128,237824,246016,245792,245824,246272,9696)
M = (4,1,0,3,2,5,11,9,7,6,10,12,16,8,14,15,17,13)
```

A short certificate shows exactly why the first near miss fails: after deleting \(3\to2\), the paths \((3,6,2)\), \((3,13,2)\), and \((3,8,11,7,2)\) are internally vertex-disjoint. Any deletion of at most two other vertices leaves a replacement for the arc. In the second, after deleting \(5\to1\), four such paths remain: \((5,4,1)\), \((5,3,1)\), \((5,0,8,1)\), and \((5,2,16,7,6,1)\).

The diagonal hypothesis therefore looks unpromising **on the matrices tested**. The search does not settle the unrestricted \(k\ge3\) question.
