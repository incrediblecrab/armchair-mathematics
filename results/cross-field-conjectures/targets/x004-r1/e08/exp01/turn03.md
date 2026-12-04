REPORT:

The zero-circulation hypothesis is **false**, already at \(m=5\). A shortest witness closes both labeled reports in six adjacent swaps. It is **not** a counterexample to Conjecture 3.15: two moves require opposite strict preferences from agent 2.

Items are labeled \(0,\ldots,4\). Cut \(k\) swaps positions \(k\) and \(k+1\), numbered from one. The last column is agent 1’s bundle, computed by round robin; agent 2 receives its complement.

| Step | Mover, cut | Report 1 | Report 2 | Agent 1’s bundle |
|---:|:---:|:---|:---|:---|
| 0 | — | `01234` | `03241` | \(\{0,1,4\}\) |
| 1 | 2, 3 | `01234` | `03421` | \(\{0,1,2\}\) |
| 2 | 1, 1 | `10234` | `03421` | \(\{1,2,4\}\) |
| 3 | 2, 1 | `10234` | `30421` | \(\{0,1,2\}\) |
| 4 | 2, 3 | `10234` | `30241` | \(\{0,1,4\}\) |
| 5 | 2, 1 | `10234` | `03241` | \(\{1,2,4\}\) |
| 6 | 1, 1 | `01234` | `03241` | \(\{0,1,4\}\) |

On her own moves, agent 1 exchanges \(0\) for \(4\) at step 2 and \(2\) for \(0\) at step 6. Her cumulative ownership change is therefore \((0,0,-1,0,+1)\). This witness extends to **every \(m\ge5\)** by appending the same new items in the same order to both reports: the first five picks are unchanged, and the suffix allocation is constant.

**Why the walk cannot be an IRR execution:** At step 1 agent 2 exchanges \(2\) for \(4\); at step 4 she exchanges \(4\) for \(2\). No fixed utility makes both moves strictly profitable. Thus no truthful prefix, choice of best-response ties, or rotation of the walk can realize it.

The exact \(m=5\) marked-item quotient had 600 vertices, 550 undirected edges, and 140 components; four components had nonzero circulation. There was no shorter nonzero walk. Of the 90 unoriented simple six-cycles, 18 had nonzero circulation. Testing both orientations of all 18 against staying and every adjacent cut found **0 of 36 feasible**: strict profitability alone was already inconsistent in every case. The proposed invariant is ruled out; the evidence remains consistent with Conjecture 3.15.
