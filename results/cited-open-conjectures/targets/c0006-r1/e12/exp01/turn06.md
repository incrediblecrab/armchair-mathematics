REPORT:

**No recolouring confined to edges incident to at most five vertices repairs the logged 28-vertex seed.** This rules out the proposed repair, not other 28-vertex colourings. No counterexample to Conjecture 4.13 was found.

The seed uses packets \(67^1,34^3,45^4,24^1,23^4,12^3,13^1,17^4,56^4,67^3\) in order, with superscripts denoting multiplicities and an edge red exactly when its labels are disjoint. Exhaustive enumeration of increasing subsets gives **0 red \(\mathrm{MC}_4\) out of 20,475** and **115 blue \(\mathrm{AP}_9\) out of 6,906,900**.

| Selected vertices | Sets hitting all 115 seed paths | Extension result |
|---:|---:|---|
| At most 3 | 0 | Impossible by enumeration; the SAT run timed out. |
| Exactly 4 | 354 | All 354 independently excluded. |
| Exactly 5 | 8,541 | All 8,541 independently excluded. |

Hitting all 115 paths is necessary: a path disjoint from the selected set keeps every edge blue. For each hitting set, the extension test froze only edges with **both** endpoints outside it and allowed all incident edges to change in either direction. At budget five, 1,402 independently checked reverse-unit-propagation additions and 940 checked assumption cores excluded all 8,541 sets.

A simpler obstruction explains most failures: delete the selected set and try reinserting each selected vertex alone, with arbitrary incident colours. At least one vertex was already impossible to reinsert for **354/354** four-sets and **8,363/8,541** five-sets. The remaining **178** five-sets passed every individual reinsertion test, but none admitted a simultaneous repair.
