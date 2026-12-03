REPORT:
**The fewest unforced edge types is 50 of 52.** All 720 labeled completions are 7-extendable with minimum degree 16, but none is minimally 7-extendable. This excludes the planted family, not the conjecture.

| External graph | Passed all 12-sets | 50 unforced types | 51 unforced types |
|---|---:|---:|---:|
| \(K_{3,3}\) | 360/360 | 144 | 216 |
| Triangular prism | 360/360 | 0 | 360 |

**Deletion certificate:** Let \(z\) be the external neighbor of \(x\) in \(F\). Delete one fixed \(G\)-edge between copies of \(a\) and \(z\). Exact matching counts over all 201,643 occupancies, representing all 9,657,700 labeled 12-sets, gave a minimum of **16** perfect matchings after deletion in every \(K_{3,3}\) completion, and **8 or 16** in every prism completion. Thus every 7-matching still extends after this deletion.

One completion attaining 50 has external parts \(\{z_0,z_1,z_2\}\) and \(\{z_3,z_4,z_5\}\), with \(z_0,\ldots,z_5\) attached respectively to \(x,y,y,c,d,e\). Its only forced types are \(xy\) and \(yz_0\). In type order \(x,a,b,y,c,d,e,z_0,\ldots,z_5\), their witness occupancies are `1221222000000` and `0001000122222`, respectively. Each witness has exactly 16 perfect matchings, still 16 after removing both endpoints, and 672 on its complement.
