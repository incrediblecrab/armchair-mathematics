REPORT:

**No counterexample exists in either tested \(k=4\) family.** The column swaps failed on connectivity: after the necessary minimality screens, no matching could repair every cut. The prism exchanges failed on minimality: every one of the 13 heavy arcs was removable.

| Modified base | Labeled bases | Bases admitting an individually eligible perfect matching | Individually eligible oriented matchings |
|---|---:|---:|---:|
| One head-column swap | 117 | 117 | 86,275,448,832 |
| Two disjoint head-column swaps | 5,382 | 5,238 | 2,188,603,574,272 |
| Four prism exchanges | 1,237 | 364 | 74,136,960 |

**Column swaps.** No one-swap tail/head partition passed all necessary screens. For two swaps, 408 partitions on 162 bases survived, with 26,147,520 eligible matchings. Checking all 988 deletion sets showed that **even adding every eligible arc at once** failed strong 4-connectivity in each of the 408 partitions. For an explicit obstruction, number the edges of graph6 ``KHaKAD@CH_`o`` lexicographically from zero. Swap head columns \((0,3)\) and \((1,4)\), and take matching tails \(\{1,2,3,10,11,12,13,14,15\}\). After deleting \(\{0,8,17\}\), no base arc leaves \(\{6,7,9\}\) for the remaining vertices. This shore contains no matching tail, so no completion repairs it.

**Prism exchanges.** Exactly 65,203,200 eligible completions passed the heavy-forest test. All were strongly 4-connected; **none had even one critical heavy arc**. The cut counts explain why. For a partition \((U,S,W)\) with \(|S|=3\), a perfect \(B\to A\) matching contributes at least \(\max(0,|U\cap B|+|W\cap A|-9)\) arcs from \(U\) to \(W\). Across all 1,237 bases and all partitions with both shores of size at least two, that lower bound was **at least three** when no base arc crossed, and **at least two** when an original heavy arc was the sole base crossing. Neither an added nor an original heavy arc can therefore be the sole crossing. Singleton shores cannot witness heavy-arc criticality either: deleting a heavy arc leaves every indegree and outdegree at least four.

One explicit prism completion has outgoing row masks, with bit \(v\) denoting head \(v\):
```
46,65588,32835,353,418,27,777,1300,216,88065,26754,1732,180744,214032,13856,137476,174144,110720
```
It passed **988/988** deletion checks, with nine vertices of each degree pair \((4,5)\) and \((5,4)\). Direct arc deletion found **68 critical arcs out of 81**. For example, after deleting \(9\to0\), four bypasses have pairwise disjoint interiors \((11,2)\), \((12,3)\), \((14,5)\), and \((16,6)\).

These are family exclusions, not a proof of the general \(k\ge3\) analogue. Nothing here challenges the \(k=2\) theorem.
