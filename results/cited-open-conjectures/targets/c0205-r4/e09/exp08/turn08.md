REPORT:

**No counterexample.** For \(t=2\), the joint cut-and-degree SAT search returned **UNSAT** across all 10 admissible degree profiles: no expansion in this family has the planted heavy cut, avoids \((3,3)\), and is minimally strongly 3-connected. This is a solver result without a separately checked proof trace. For \(t=3\), the unrestricted search timed out. The hypothesis is dead at \(t=2\) and unresolved at \(t=3\).

| \(t\) | Vertices | Strong-connectivity deletion checks passed | Arcs | Critical heavy / total heavy | Fewest dispensable heavy observed: greedy → local search |
|---|---:|---:|---:|---:|---:|
| 2 | 16 | 137/137 | 56 | 3/14 | 14 → 11 |
| 3 | 23 | 277/277 | 81 | 6/21 | 22 → 15 |

Both listed graphs avoid \((3,3)\). The shore expansion achieved its intended local effect: at \(t=3\), **\(1\to10\)**, which realizes the formerly obstructive quotient arc \(F_1\to F_4\), is itself critical alongside the planted **\(1\to13\)**. Their head sides are disjoint, as required. But \(0\to14\), for example, is dispensable: even without it, the three paths \(0\to4\to14\), \(0\to18\to6\to14\), and \(0\to19\to1\to13\to14\) have disjoint interiors. No deletion of two other vertices can block all three.

**Reconstruction.** Number vertices from zero in fiber order \(F_0,\ldots,F_8\). Bit \(j\) of row \(i\) denotes \(i\to j\). Each witness is `(tail, head, Xmask, Smask)`; with \(Y=V\setminus(X\cup S)\), the indicated arc is the sole crossing from \(X\) to \(Y\). These lists give **all** critical heavy arcs in each realization.

```text
t=2 rows: [12808,33412,16769,4672,4616,2372,35072,16481,2240,9232,10264,4368,9232,1034,32803,16422]
witnesses: [(0,13,51711,4608), (1,9,49638,2049), (10,11,13840,10)]

t=3 rows: [802832,5252096,2099209,6293504,49696,655888,180224,72704,2102400,1053700,6272,2162689,65920,114688,270400,8288,264256,786468,41024,131098,773,4194314,1048842]
witnesses: [(1,10,8382591,768), (1,13,7348110,65537), (2,3,1572853,2621440),
            (7,16,1152,6144), (8,21,5504,67584), (9,12,8383103,1280)]
```

The strongest local exclusion at \(t=3\) allowed **arbitrary deletions** from the listed 81-arc graph and **up to six new arcs** anywhere permitted by the hypothesis. Every such counterexample search was UNSAT; seven additions timed out. Thus 15 dispensable arcs is an observed score, not a proved optimum. These results do not challenge the \(k=2\) theorem or settle its \(k=3\) analogue.
