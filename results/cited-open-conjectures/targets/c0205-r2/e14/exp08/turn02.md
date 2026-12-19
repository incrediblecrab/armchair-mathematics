REPORT:

**No counterexample exists among the two-sheet lifts of this base.** The base has 28 arcs: 9 internal to each side, 3 from \(X\) to \(Y\), and 7 heavy arcs. Fixing the seven heavy signs to zero by sheet relabeling leaves **\(2^{21}=2,097,152\)** independent signings, not \(2^{29}\). None passed all seven heavy-arc separator tests, even before requiring strong 3-connectivity.

Of the signings, **2,090,171 were strongly 3-connected** and 6,981 were not. The exact distribution among the strong lifts was:

| Critical heavy pairs (out of 7) | 0 | 1 | 2 | 3 | 4–7 |
|---|---:|---:|---:|---:|---:|
| Strong signings | 2,063,653 | 24,864 | 1,629 | 25 | 0 |

The test enumerated every ordered cut \((L,S,R)\) with both shores nonempty and \(|S|=2\). No arc from \(L\) to \(R\) certifies failure of strength; a specified heavy lift as the sole crossing arc certifies its endpoint separator after removal. Smaller separators are covered by padding while retaining the two endpoints. Sheet exchange gives the same result for the mate of each tested arc. Thus **every strong lift has at least eight removable arcs**, and the bound is attained.

For a rebuildable extremizer, label \(x_i=i,\ y_i=4+i\), with sheet-one labels offset by 8. Give sign one to exactly
\[
(0,2),(1,0),(1,3),(2,0),(3,1),(3,2),(4,5),(4,6),(4,7),(6,4),(7,4).
\]
Direct reachability passed **137/137** vertex deletions of size at most two. The lift has eight vertices of each degree pair \((3,4)\) and \((4,3)\), but only **48/56** arcs are critical. Its three critical sheet-zero heavy arcs and their separators are \(4\to1:\{8,11\}\), \(6\to3:\{7,9\}\), and \(7\to0:\{3,9\}\).

This exhausts the specified signed base. It does not exclude other two-sheet lifts or settle the general \(k\ge3\) question.
