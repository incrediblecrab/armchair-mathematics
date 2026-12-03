REPORT:

**No counterexample exists in the \(d=5\) matching-extension family** under the stated reductions, even with arbitrary incidence masks. This rules out the proposed starting family for \(k=4\), not the conjecture in general.

For \(d=5\), a strict improvement requires \(b+L\le M+3\). Across all 34 isomorphism types of \(G[X]\), the common-clique and edge-budget tests gave an upper bound of \(q=0\) for 20,494 row-degree profiles and \(q=1\) for the other 1,376. Thus no \(q\ge2\) host survived.

For \(q=0,1\), the core and matching vertices form one clique. I used an exact containment test: \(G\) contains \(K_s\vee P_4\) iff deleting \(n-s-4\) vertices from \(\overline G\) leaves a subgraph of \(P_4\) plus isolates. Adding a missing host edge means deleting that edge from \(\overline G\). For \(q=1\) with six nonuniversal clique vertices, all 22,952 incidence orbits were exhausted. Of 18,575,929 positive-gap, \(H\)-free mask cases, 8,690 passed every addition inside \(X\), but **none** passed every clique-to-\(X\) addition. With seven or more nonuniversal clique vertices, only four cases reached the containment test; all four failed an addition inside \(X\). No \(q=0\) case survived.

For **\(d=7\)** with arbitrary masks, all 1,044 shapes of \(G[X]\) ruled out \(q\ge3\). At \(q=2\), only three shapes passed the necessary tests. The reported star profile is also impossible: each of its six leaves misses one core vertex, its hub misses none, and \(L\le4\). If a matching endpoint missed the hub, each leaf would need to touch that endpoint or its mate to have a common \(s\)-clique for its missing edge to the endpoint. That costs at least six edges. Hence the hub sees all four matching endpoints. One matched edge, the hub, and an endpoint of the other edge already form a \(P_4\) complete to the core.

Cyclically invariant reduced core masks yielded no survivors for \(d=5,7,11,13\), even without symmetry on \(G[X]\) or the matching incidences. The evidence is against this construction: \(d=5\) is exhausted, and the remaining \(d=7\) profiles are not certified graphs.
