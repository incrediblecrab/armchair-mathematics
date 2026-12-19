REPORT:

**Three cops clear every tested touched-component profile with six exclusives**, for both the \((2,4)\) and \((3,3)\) splits. From the specified position \((v,x,y;r)\), capture takes at most **five cop turns**, including the final capture move. One designated cop need never leave \(\{v,x,y\}\). This supports the guard-choice hypothesis; it does not settle the conjecture.

| Exact count, up to profile symmetry | \((2,4)\) | \((3,3)\) |
|---|---:|---:|
| Eligible induced-\(P_6\)-free roots | 391 | 262 |
| Roots with no certified covering pair, retained | 81 | 33 |
| Certified covering pairs enumerated | 1,099 | 876 |
| Roots with a covering pair and jointly realizable first replies for each pair separately | 310 | 224 |
| Roots surviving one deletion round | 78 | 67 |
| Roots surviving two deletion rounds | 31 | 28 |
| Roots surviving the guarded fixed point before naming witnesses | 0 | 1 |
| Roots remaining after naming witnesses | **0** | **0** |

The test allowed arbitrarily many shared and neutral vertices, not just one shared neighbor. Each unnamed robber vertex was represented by its adjacency mask on the named vertices and its membership in \(H\). A transition between types was allowed whenever their adjacency was compatible with the component constraints and induced-\(P_6\)-freeness on the named graph plus those two vertices. This gives the robber *at least* its real moves; the cops used only named vertices. Deleting the starting state therefore certifies clearance in every actual extension represented by that case. In particular, a jointly realizable first reply was not counted as indefinite evasion.

The sole exceptional root is reproducible. Label the exclusives \(0,\ldots,5\), with \(v,x,y,r=6,7,8,9\). Its open-neighborhood bitmasks, in vertex order, are `(688,680,152,774,773,259,384,71,120,27)`, with bit \(i\) denoting vertex \(i\). The guarded move to \((y,0,5)\) forced an exterior reply of mask **576, 594, or 730**. Naming 594 or 730 cleared the root. With 576 named, the alternative move to \((v,0,3)\) forced one of **12 shared masks**. Eleven cleared directly; the last, 1920, required one more presence-or-absence split on exterior masks 1627 and 1883. Across the 18 exhaustive cases, the starting state was deleted in rounds 1, 2, 3, 4 in **4, 11, 2, 1** cases respectively.

All 18 concrete named graphs had **zero induced \(P_6\)** and **zero surviving rows** in the unrestricted three-cop fixed point. There is no finite counterexample from these profiles.
