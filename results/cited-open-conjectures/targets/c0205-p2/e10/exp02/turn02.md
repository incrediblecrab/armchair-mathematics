REPORT:

**No counterexample exists in the specified rotation-invariant family.** Exactly 1,060,700 labeled configurations satisfied the degree condition and were strongly 3-connected. Every one had at least **six dispensable arc orbits**, meaning 18 distinct arcs that could each be deleted individually without destroying strong 3-connectivity. Exactly 8,608 configurations attained this minimum, with 19 critical orbits out of 25.

| Seam arcs | Degree-valid ordered cap pairs | Strongly 3-connected |
|---|---:|---:|
| None | 678,108 | 595,288 |
| Clockwise only | 369,970 | 232,706 |
| Counterclockwise only | 369,970 | 232,706 |
| Both directions | 76,780 | 0 |

Of the \(4^9\) patterns per cap, 1,440 passed the private degree test and 1,298 retained access in both directions between the surviving seam and every private survivor under every deletion of at most two vertices. For those caps, the combined test checked whether any directed cut of the surviving seam could be blocked within the remaining vertex-deletion budget. Criticality was tested by removing **one arc**, not its orbit. The zero in the last row also has a direct explanation: deleting the other two seam vertices forces each seam vertex to have an incoming and an outgoing private neighbor in *each* cap. A bidirected seam therefore makes both semidegrees at least four.

One configuration attaining the minimum is given below. Each pair denotes an arc from its first vertex to its second; apply the simultaneous rotation \((0\,1\,2)(3\,4\,5)\cdots(18\,19\,20)\) zero, one, and two times. There are no other arcs.

```text
A: (0,3) (3,0) (1,3) (0,6) (6,0) (3,6) (6,3) (3,9) (9,3) (6,9) (9,6) (7,9) (9,10)
B: (0,12) (12,0) (0,15) (12,15) (15,12) (12,16) (12,18) (18,12) (15,18) (18,15) (16,18) (18,19)
```

Direct reachability checks on this 21-vertex digraph passed all 232 vertex-deletion sets. Its dispensable orbit representatives were exactly \((0,3),(6,3),(6,9),(0,15),(12,15),(12,18)\). For example, after deleting \(0\to3\), three internally vertex-disjoint detours remain: \(0\to6\to3\), \(0\to5\to11\to9\to3\), and \(0\to12\to16\to13\to1\to3\). No two deleted vertices can block all three without deleting an endpoint.

The glued-cap hypothesis is exhausted under the stated symmetry and degree restrictions. This rules out that family, not a counterexample to the higher-\(k\) analogue in general.
