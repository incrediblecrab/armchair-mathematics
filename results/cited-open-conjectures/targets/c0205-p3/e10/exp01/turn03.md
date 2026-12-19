REPORT:
**The profile \((n,k,p,d,q)=(14,3,0,7,4)\) is excluded.** None of the 32 combinations of eight heavy-forest types and four gate types can give all eleven heavy arcs a sole-crossing witness. No digraph survived to the 106 intact-deletion checks or the 49 arc-blocker checks.

The table counts forest types still feasible after each cumulative test. All columns enforce the available zeros at each heavy row and column of \(I+A\).

| Four-gate pattern | Sole crossing and subset expansion | Also nonpivot coverage | Also exact internal degree margins |
|---|---:|---:|---:|
| Matching | 8 | 8 | 0 |
| Repeated tail only | 0 | 0 | 0 |
| Repeated head only | 0 | 0 | 0 |
| Repeated tail and head | 0 | 0 | 0 |

The enumeration covers all gate patterns: the gates must contain a matching of size three, since a vertex cover of size at most two would separate the surviving \(X\) from \(Y\). For the forests, a witness \((L,S,R)\) spends \(|R|-1\) zeros at its heavy tail row and \(|L|-1\) at its heavy head column, ten in total. These expenditures are disjoint at each line. A tree on \(v\) lines therefore has \(9v-10(v-1)=10-v\) unused zeros. With at least two unused zeros per leaf, the only nontrivial components are paths of orders 2–6 and \(K_{1,3}\). An isolate would require at least \(9+4\cdot2=17\) unused zeros against 16 available. Balancing the two seven-vertex shores gives the eight forest types.

The decisive test for the matching allowed **unrestricted mixed cuts**. For each proposed witness, the two internal shore matrices had to admit their prescribed binary row and column sums with no entry crossing \(L\to R\). Different heavy arcs could use *different* internal matrices and gate placements of the same type—a relaxation of the joint problem. Even then, no assignment of witness sizes fit the forest’s line capacities. Direct enumeration of unused-zero allocations and an independent tree dynamic program agreed. Neither the pure-cherry rule nor the mixed-endpoint restriction was needed for exclusion.

This profile is a dead end for a counterexample. The \((d,q)=(8,3)\) profile was not tested here, and the computation does not settle the unrestricted \(k\ge3\) question.
