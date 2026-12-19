REPORT:
**The protected-cut splice is ruled out.** At \((k,n)=(3,18)\), the exact minimum is **eight dispensable arcs**, four per bag. All eight planted witnesses can coexist, but the splice cannot be minimally strongly 3-connected.

The lower bound covers **asymmetric bags and arbitrary matching pairings**. Let \(T\) be the three exit tails and \(H\) the three entrance heads of one bag. For a partition \((U,K,W)\) of that bag, an internal sole-crossing witness can use this partition only if
\[
|K|+\min\{|T\cap U|,\ |H\cap W|\}\le 2.
\]
To see necessity, let \(b\) be the number of witness deletions in the opposite bag. If both port counts exceed \(b\), some exit from \(U\) survives into that bag. From its head there is no path within the surviving opposite bag to an entrance into \(W\), since that would bypass the sole crossing. But deleting those \(b\) vertices and the heads of the other \(3-|H\cap W|\) entrances then traps that exit head in the opposite bag **in the original digraph**, using at most two deletions. Conversely, when the inequality holds, deleting \(K\) and the opposite endpoints of the smaller port set blocks all exterior detours.

I enumerated all **1,680 labeled port choices**, in **210 symmetry orbits**, with internal adjacency free subject to the planted cut and degree requirements. Allowing at most three heavy arcs without a sole-crossing witness was UNSAT in every orbit, with **1,619,083 RUP checks** including final contradictions. Reversing the second bag gives the same lower bound there.

**An attainer, not a counterexample:** label the bags \(0,\ldots,8\) and \(9,\ldots,17\). The first bag’s internal outgoing masks, with bit \(v\) denoting head \(v\), are `[134,49,163,336,266,324,416,108,25]`. Put the reversed arcs in the second bag, shifted by 9. Add \(i\to i+9\) for \(i=0,1,2\) and \(i+9\to i\) for \(i=3,4,6\).

This digraph has no \((3,3)\) vertex and passes **172/172** connectivity checks. Direct arc deletion finds **56 of 64 arcs critical**, including **10 of 18 heavy arcs**. The four dispensable arcs in the first bag are \(1\to4,\ 2\to5,\ 7\to5,\ 7\to6\); the other four are their shifted reversals. Thus the obstruction is minimality, not connectivity. The unrestricted \(k\ge3\) question remains unresolved.
