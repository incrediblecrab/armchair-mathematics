REPORT:

**Neither crossed-grid family admits a counterexample.** Across all 9,072 truthful profiles, the reachable graph of full bid pairs had no directed cycle. Every legal IRR execution in these families therefore reaches an adjacent-swap PNE, for every consistent additive utility profile and every choice among tied best responses.

| Grid | Truthful profiles | Reachable vertices | Retained edges | Longest retained path | Cyclic profiles |
|---|---:|---:|---:|---:|---:|
| 3×4 | 1,296 | 80,532 | 139,470 | 34 swaps | 0 |
| 3×5 | 7,776 | 121,392 | 155,520 | 14 swaps | 0 |

Vertices and edges are counted separately for each truth. At every reachable bid pair, the search recomputed round robin for every current adjacent swap by either agent. It retained a swap exactly when some true top-\(k\) count increased for the mover. With \(D_k\) the change in that count and \(d_k>0\) the corresponding true utility gap, the payoff change is \(\sum_{k<m}d_kD_k\). Thus every strictly profitable swap was retained, whether or not it was a best response. Exhaustive depth-first search found zero back edges, so there was no candidate loop requiring a fixed-utility feasibility test.

The larger grid had a shorter maximum path: 14 swaps versus 34. These are upper bounds on legal execution lengths, not claims that one utility profile realizes either maximum. The crossed-grid hypothesis is ruled out for both specified sizes; the result supports Conjecture 3.15 without settling it in general.
