REPORT:
**No counterexample occurs in the specified inflation family.** At \((k,\ell)=(4,9)\), all 818,202 admissible inflations on 28 vertices contain a blue ordered \(\mathrm{AP}_9\). The minimum longest blue alternating path has exactly 9 vertices, both with and without a deleted class.

The interval DP gave these exact counts by longest blue path length:

| Deleted classes | 9 | 10 | 11 | 12 | 13 | 14 |
|---|---:|---:|---:|---:|---:|---:|
| None | 2,511 | 5,646 | 2,167 | 287 | 15 | 0 |
| One | 96,633 | 404,717 | 248,375 | 52,661 | 4,980 | 210 |

An independently checked minimizer doubles parent classes **1, 8, 9, 14** and leaves every other class single. Enumerating all **6,906,900** sorted nine-sets found exactly **12** blue \(\mathrm{AP}_9\) copies; one follows the expanded vertices \(1,23,2,8,3,7,4,6,5\). The red count was \(\sum_{i<j}A_{ij}(A^3)_{ij}=0\).

Deleting one class and doubling five others therefore does not overcome the blue-path obstruction. This rules out the tested family, not other 28-vertex colourings, and does not settle Conjecture 4.13.
