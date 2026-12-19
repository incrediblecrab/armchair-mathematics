REPORT:

**None of the 11 profiles at \((k,n)=(3,12)\) admits a counterexample.** The exhaustive computation found that every minimally strongly 3-connected digraph on 12 vertices has a vertex of indegree and outdegree 3. Combined with the reported exclusions through order 11, which were not rerun here, a \(k=3\) counterexample would need **at least 13 vertices**. This does not settle the higher-\(k\) question or challenge the \(k=2\) theorem.

The enumeration covered **15,728 profile/forest orbits**, representing **1,082,358,693 labeled profile/forest instances** on fixed parts. It included isolates, distinguished the head and tail copies of the \(R\) vertex, and forbade their loop. Orbit weights matched independent labeled forest counts. No light-arc matching was assumed.

| \((r,p,q,\ell,h)\) | Orbits | Empty individual domain | Common-endpoint conflict | Tree-wide conflict | Remaining joint SAT: UNSAT |
|---|---:|---:|---:|---:|---:|
| (0,4,8,3,11) | 105 | 28 | 72 | 4 | 1 |
| (0,5,7,3,10) | 357 | 39 | 222 | 81 | 15 |
| (0,5,7,3,11) | 242 | 13 | 145 | 82 | 2 |
| (0,5,7,4,11) | 242 | 14 | 136 | 72 | 20 |
| (0,6,6,3,9) | 384 | 45 | 233 | 77 | 29 |
| (0,6,6,3,10) | 468 | 20 | 302 | 114 | 32 |
| (0,6,6,3,11) | 316 | 13 | 198 | 100 | 5 |
| (0,6,6,4,10) | 468 | 70 | 197 | 129 | 72 |
| (0,6,6,4,11) | 316 | 13 | 161 | 109 | 33 |
| (0,6,6,5,11) | 316 | 59 | 121 | 100 | 36 |
| (1,5,6,2,12) | 12,514 | 2,582 | 9,398 | 435 | 99 |
| **Total** | **15,728** | **2,896** | **11,185** | **1,303** | **344** |

**The decisive obstruction was compatibility, not the absence of individual cuts.** In 12,832 orbits, every heavy arc individually had a sole-crossing cut compatible with the degrees and separator conditions. But cuts for arcs with a common head require disjoint tail sides, and dually for a common tail. This restriction was checked directly from the definitions on all 2,007 overlapping cut-pair types: even the maximal digraph allowed by each pair either had common-head indegree below four or failed strong 3-connectivity after a deletion of at most two vertices. The final 344 orbits passed tree-wide compatibility, but none admitted a single shared arc assignment realizing all the cuts.

**Checkable certificates:** Turn 3 gives an obstructed arc for each empty-domain orbit. Turns 6 and 8 regenerate and unit-propagation-check UNSAT proofs for every other orbit; turn 7 gives the cut-pair certificates. The SHA-256 digests of the regenerable proof streams are `0ddc160e887e4980cada51befb156df0c5072a4d229825d969d56bf17be0b706` for the 12,488 endpoint/tree conflicts and `88e2315d04af0c46f11e0cda0449c8d008fe4d70f2cf62d9f0f036729ee03203` for the final 344 joint instances.
