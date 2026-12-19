REPORT:
**No boundary repair works at \((4,9)\) for widths 5, 7, or 9.** Among width-9 repairs avoiding both red path orientations, the exact minimum number of blue monotone 9-cycles is **one**. The seed attains it: coloring \(ij\) red iff \(j-i\le2\) for \(i<j\) gives zero red paths in each orientation, and its sole blue cycle has vertices \(0,3,6,\ldots,24\).

| Width | Free edges | Distinct red-path clauses | Blue-cycle clauses sufficient for UNSAT | Independently checked RUP additions |
|---:|---:|---:|---:|---:|
| 5 | 45 | 506 | 140 of length 3 | 26 |
| 7 | 91 | 2,180 | 3,675 of lengths 4–5 | 207 |
| 9 | 153 | 6,422 | 30,459 of lengths 5–6 | 683 |

Each proof replay reached a root conflict. Thus any \(K_{25}\) counterexample must change at least one seed edge incident to a vertex in \(\{9,\ldots,15\}\). Deleting vertex 24 from the seed destroys its only blue cycle, so \(R_{\mathrm{ref}}(P_4^{\mathrm{alt}},C_9^{\mathrm{mon}})\ge25\). The boundary-repair hypothesis is ruled out; equality with the conjectured 25 remains open.
