REPORT:

**No counterexample exists among pentagonal-bipyramid subdivisions for \(k=2\) or \(k=3\).** Every such subdivision of odd girth at least 7 admits a \((5:2)\)-coloring, and every one of odd girth at least 9 admits a \((7:3)\)-coloring. This rules out the hypothesis at both parameters, including asymmetric rim and spoke lengths. It does not settle the conjecture for other planar graphs.

The exact search used all 151 simple core cycles and all 1,884 edge-parity patterns up to rim symmetry and hub exchange. No case remained unresolved.

| \(k\) | Lengths searched | Branch nodes | Length boxes certified by a coloring |
|---|---|---:|---:|
| 2 | 1–6 | 65,407 | 37,476 |
| 3 | 1–8 | 6,453,402 | 3,583,313 |

The certificates used actual \(k\)-subsets of a \(q=2k+1\) palette. For endpoint sets intersecting in \(t\) colors, the shortest feasible even path has length \(2(k-t)\), and the shortest feasible odd path has length \(2t+1\): two steps can replace one color, and an odd path needs a final step to a disjoint set. The search fixed the hubs’ intersection size and checked compatible rim sets around the pentagon. A coloring at a box’s lower corner certifies the whole box by backtracking. Otherwise, a too-short odd cycle forces at least one of its paths to lengthen, giving an exhaustive branch rather than a sample.

Consequently, the maximum normalized separation, measured as path-event probability minus \(L/q\), was **zero** in every parity orbit with an odd edge. Zero is attained by putting all multiplier weight on one odd edge of length 1 and taking all other lengths maximal: its endpoints agree with probability at least \(1/q\), exactly the allowed bound. In the all-even orbit the maximum was \(-2/q\), since all terminal sets can coincide.

The length caps lose no cases: shorten any longer odd path to \(q\) and any longer even path to \(q+1\). Every core cycle using a shortened path has at least two other edges, so its length remains at least \(q+2\). The certified coloring then extends back to the original lengths.
