REPORT:

**No counterexample exists in this two-sheet family, at any voltage weight.** Among all 28,878,840 strongly 3-connected lifts, at most **one of the six** \(Y\to X\) arc orbits was critical. Thus every such lift has at least ten arcs that can individually be deleted while preserving strong 3-connectivity.

| Normalized voltage assignments, across all 18 matrices | Not strongly 3-connected | Strong, 0 critical heavy orbits | Strong, 1 critical heavy orbit | Strong, 2–6 critical heavy orbits |
|---|---:|---:|---:|---:|
| Weight \(\le 4\) | 96,685 | 30,605 | 8,556 | 0 |
| All weights | 8,869,896 | 28,711,080 | 167,760 | 0 |

The unrestricted search covered all \(18\cdot 2^{21}=37,748,736\) tree-normalized assignments. For all 137 vertex-deletion sets \(S\) of size at most two, the test considered cuts \((L,S,R)\) with both sides nonempty. Zero arcs from \(L\) to \(R\) certifies failure of strong connectivity; exactly one certifies that arc’s criticality in a strongly 3-connected lift. Sheet exchange supplies the mate’s witness.

**Example attaining the maximum of one.** Take the prescribed quotient with \(Y\to X\) row supports \(\{0\},\{2\},\{1,2,3\},\{3\}\), in row order. Give bit one only to \(x_2\to x_1,\ y_1\to y_3,\ y_0\to x_0\). Number \(x_i=i,\ y_i=4+i\), adding 8 on sheet one. An independent reachability check passed all 137 deletions. The degree pairs \((d^-,d^+)\) were eight \((4,3)\) and eight \((3,4)\). After deleting \(4\to8\) and vertices \(\{2,5\}\), the set reachable from 4 was exactly \(\{0,1,3,4,6,7\}\), excluding 8. Yet removing any arc in the other five heavy orbits still passed all 137 deletions. Exactly 46 of 56 arcs were critical.

The family fails on **minimality**, not on the degree condition. Its exclusion does not settle the general \(k\ge3\) question.
