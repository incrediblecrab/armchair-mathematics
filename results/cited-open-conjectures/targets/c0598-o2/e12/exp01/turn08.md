REPORT:
**The hypothesis holds for all 29 cores.** No robber start survives both the split-opening and two-exit tests. The search used no attachment-degree cap, so it rules out the order-26 branch \((\Delta,|H|)=(11,14)\) before assembly. No candidate counterexample remains in that branch.

| Exact filter | Survivors |
|---|---:|
| Nonempty core/mask pairs of size 1–9, plus complements of induced \(C_4\)s | 434,156 |
| Adding \(v,x\) preserves \(P_6\)-freeness | 4,035 |
| \(H-X\) has a component that is not one-cop-win | 91 |
| Doubled opening to \(x\) admits a start in the confined-game fixed point | 52 masks on 7 cores; 642 mask/start pairs |
| One reachable component passes the two-exit test for every entry from the same start | **0** |

No size-ten mask passed the component test. For distinct attachments, the split-opening fixed point retained 201 nonadjacent and 218 adjacent different-mask pair types, plus 52 identical-mask types for each adjacency choice.

The decisive obstruction was compatibility **across entries**, not the absence of individual exits. Of 1,015 pair-compatible nonadjacent mask triples, 628 reached the exit-game calculation with \(x\) and both proposed exits present. They produced 1,884 local witness records. Nevertheless, all 642 mask/start pairs were deleted on the **first** pruning pass—even allowing different first replies within the chosen component for different entries. No degree or multiplicity bound was needed.

Under the reductions in the research log, only \((\Delta,|H|)=(10,15)\) remains at order 26. This is evidence for the conjecture at \(k=6\), not a proof of it.
