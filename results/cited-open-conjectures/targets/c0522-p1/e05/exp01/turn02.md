REPORT:

**The degree-four, distance-three branch at \((k,\nu)=(6,22)\) is excluded.** Neither rectangle leaves a surviving mask histogram. The simultaneous zero-mask test alone does **not** close the \(3+7\) branch; the decisive step is requiring deletion witnesses for the one-bit vertices as well.

| Necessary conditions imposed, cumulatively | \(3+7\) root | \(5+5\) root |
|---|---:|---:|
| Root rectangle and row-degree budgets, up to permutations of \(P\) | 1,420 | 112 |
| Fewer than four full-mask vertices | 1,388 | 0 |
| All zero-mask witnesses fit shared degree budgets | 162 | 0 |
| Their assignments avoid forced unmatchable odd cuts | 32 | 0 |
| All zero- and one-bit witnesses fit and avoid those cuts | **0** | **0** |

For the full-mask filter, let \(t,z\) count full and zero masks. The 24 available row incidences give \(z\ge 3t-7\). If \(t\ge4\), every zero-mask partner must meet at least four full-mask vertices: a \(5+5\) witness requires four directly, and a \(3+7\) witness uses all full columns because its two rows are saturated. Thus \(4z\le3t\), impossible for \(t\ge4\).

The final zero also has a counting explanation. Call a vertex outside \(P\cup\{x\}\) **light** if its mask has weight at most one. For a light vertex \(y\), a deletion witness for \(xy\) must split into two odd components after deleting \(xy\): any third component consists of common \(H\)-neighbors of \(x,y\), of which there is at most one. A nonempty Tutte barrier would therefore have size one and leave a singleton needing eight \(H\)-neighbors, exceeding \(\Delta(H)\le7\). A singleton endpoint component is likewise impossible. With \(5+5\) excluded, every light vertex consequently needs a \(3+7\) witness.

Such a witness uses two saturated rows with the same six neighbors besides \(x\). There are at most two distinct six-vertex pools among four rows. **Each pool can serve at most two light vertices**: three partners plus its two rows would be completely joined in \(H\) to five pool vertices. On those ten vertices \(G\) is a subgraph of \(K_5\sqcup K_5\), whose exact perfect-matching count is zero. Theorem 2.1 forbids this: \(\delta(G)\ge14\) ensures nonbipartiteness, and \(6=(22+2)/4\).

Thus at most four light vertices can have witnesses. But outside the initial six-column pool there are eleven columns, with at most twelve incidences from the two remaining rows. At least **five** are light. This contradiction needs no regularity assumption. It rules out the specified branch, not the conjecture.
