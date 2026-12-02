REPORT:

**No counterexample in the tested range.** All **823 inequivalent eligible deletions** from 4-connected plane triangulations on at most 13 vertices admit a coloring satisfying Conjecture 1.4. This rules out the short-hole hypothesis in that range, not for larger triangulations.

| Rim length | Rim vertices dropping to degree 3 | Inequivalent deletions | Extending rim patterns, min–max |
|---:|---:|---:|---:|
| 4 | 2 | 187 | 8–10 |
| 4 | 4 | 1 | 4 |
| 5 | 2 | 554 | 19–26 |
| 5 | 3 | 80 | 9–15 |
| 5 | 5 | 1 | 5 |

More degree drops narrowed the set of extending patterns, but never emptied it. The two wheels were the unique minima for their rim lengths. With rim positions fixed in cyclic order and colors numbered by first appearance, their complete extension lists were:

- **Square wheel:** `0012`, `0112`, `0120`, `0122`.
- **Pentagonal wheel:** `00112`, `00122`, `01120`, `01122`, `01220`.

`plantri` was unavailable, so the enumeration used inverse fan insertion from the octahedron, deduplicating rotation systems up to relabeling and reflection. The parent counts at orders 6 through 13 were **1, 1, 2, 4, 10, 25, 87, 313**. For each eligible marked parent, SAT tested every rim pattern modulo color permutation: 15 for a square and 51 for a pentagon, totaling **35,205 disk–pattern tests**. No edge-properness clauses were imposed. Every reported extension was checked directly by counting distinct colors in each residual open neighborhood.
