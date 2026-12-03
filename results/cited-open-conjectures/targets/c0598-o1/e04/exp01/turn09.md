REPORT:

**The rim-confinement hypothesis is false.** There is a 20-vertex \(P_6\)-free graph whose **unique induced \(C_6\)** is dominating, yet three cops confined to it cannot catch the robber, even if they may leave the rim for the capturing move. The graph has unrestricted cop number **exactly 2**, so it does not refute Sivaraman’s conjecture.

**Construction.** Start with the cycle on \(\mathbb Z/6\). For each three-element subset \(T\) that is not three cyclically consecutive vertices, add a vertex \(x_T\) with rim neighborhood exactly \(T\). Join every pair of distinct exterior vertices except \(x_{D\cup\{a\}},x_{D\cup\{b\}}\) when \(D=\{i,i+3\}\) is a diameter and \(a,b\) lie on opposite open arcs between its endpoints. This specifies all edges: there are 14 exterior vertices, 12 omitted exterior edges, and 127 edges in total.

**Exact path and game certificates.** Exhaustive induced-path extension counted \(20,254,1020,834,192,0\) oriented paths on \(1,\ldots,6\) vertices. Closing the induced five-vertex paths counted exactly one induced six-cycle.

For each cop multiset \(C\), initialize \(S(C)=V\setminus N[C]\). Simultaneously retain \(r\in S(C)\) exactly when every legal cop move \(C\to C'\) admits a robber reply in \(N[r]\cap S(C')\), including passes. Over all 56 rim triples, the total number of surviving states was **\(200\to116\to116\)**. At the fixed point, 20 triples had one surviving robber start each, 30 had two each, and six had six each. Thus **every** initial rim triple permits indefinite evasion. Four distinct rim cops, by contrast, dominate the graph.

The abstraction predicted this failure: 506 initial states survived in the pair-transition arena, and 434 still survived after enforcing joint three-position realizability. The explicit graph shows that the evasion is not an artifact of incompatible abstract transitions.

**Unrestricted check.** The one-cop game had 126 safe states, already a fixed point, with a surviving start against every cop placement. Two cops on \(x_{\{0,2,4\}}\) and \(x_{\{1,3,5\}}\) dominate the graph and capture on their first turn. The unrestricted three-cop computation independently gave \(1760\to0\) safe states. The obstruction is confinement to the rim, not a need for four cops.
