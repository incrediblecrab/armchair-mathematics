REPORT:
**No 28-vertex counterexample exists in either star-repair family.** After deleting vertex 6, only the original forward order survived among 52 directed cyclic cuts. After deleting 6 and 14, only the original forward order survived among 50 cuts. Every rejected cut already contained a blue \(\mathrm{AP}_6\).

A gap \(g\) means insertion after exactly \(g\) core vertices. Deleting any fresh vertex from an avoider must leave an avoider, so every subtuple of a feasible gap tuple must itself be feasible.

| Deleted vertices | Exact placement result |
|---|---|
| 6 | Only gaps 5 and 6 admitted one fresh vertex. Of all 378 two-vertex placements, only \((5,5),(5,6),(6,6)\) survived this filter. All three were UNSAT by unit propagation. |
| 6 and 14 | Exactly six of 351 gap pairs were feasible: \(\{5,6\}\times\{11,12,13\}\). Every feasible pair uses one gap from each set, so no triple can have all three pairs feasible. This excludes all 3,276 three-vertex placements. |

Independent fixed-gap enumeration and DPLL reproduced the SAT results. The original 27-vertex witness had zero red \(\mathrm{MC}_6\) and zero blue \(\mathrm{AP}_6\) on all 296,010 sextuples, giving \(R_{\mathrm{ord}}(\mathrm{MC}_6,\mathrm{AP}_6)\ge 28\). **The specified repair hypothesis is exhausted; equality at 28 remains unresolved.**
