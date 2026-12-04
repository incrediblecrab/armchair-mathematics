REPORT:

**No counterexample.** Inserting two or three items into `dbac` and `bcda` cannot produce an adjacent-best-response cycle from truth, **for any consistent additive utilities**. This rules out the proposed construction, not Conjecture 3.15 in general.

| Items | Truthful ranking pairs, up to renaming | Tested \((H_1,H_2)\) cases | Longest execution in those cases | Ranking pairs reaching `dbc` / `dcb` |
|---:|---:|---:|---:|---:|
| 6 | 450 | 1,800 | 11 moves | 16 / 0 |
| 7 | 7,350 | 29,400 | 14 moves | 246 / 0 |

The all-utilities result follows from a second exhaustive search. At each full bid vector, I discarded a swap only if it gave the mover the same bundle as staying, or if another admissible bid gave a bundle whose sorted true ranks were componentwise no worse and strictly better somewhere. Neither discarded swap can be a strictly profitable best response. The reachable graphs retaining **all** other swaps had 1,393 vertices and 1,029 edges for six items, and 23,461 vertices and 17,570 edges for seven, summed across ranking pairs. None contained a directed cycle.

The obstruction is the `b,c` crossing. For example, with six items and utilities \(5,4,3,2,1,0\) in each truthful order, a legal path is `(efdbac, bcdaef)` → `(efdbac, bdcaef)` → `(edfbac, bdcaef)` → `(edfbac, dbcaef)`. Agent 2 has reached `dbc`, but swapping the adjacent `b,c` now replaces her bundle \(\{d,b,c\}\) with \(\{d,c,a\}\), dropping her payoff from 12 to 9. Across the entire family, even the graph that overestimates legal moves never reaches a report where agent 2 ranks `c` above `b`.
