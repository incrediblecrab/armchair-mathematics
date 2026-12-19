REPORT:
**The single-gateway hypothesis first fails at \(|H|=12\). The resulting graph is not a counterexample to Sivaraman’s conjecture:** it is \(P_6\)-free and has cop number exactly three.

Take \(F=K_{2,2,2}\) with parts \(\{a,a'\},\{b,b'\},\{c,c'\}\). The vertices of \(H\) are the 12 edges of \(F\); two are adjacent exactly when they are disjoint. Add a gateway \(x\) adjacent to the four edges incident with \(a\), then add a leaf \(v\) adjacent only to \(x\). In this 14-vertex graph, exactly **0 of 3,003** six-vertex subsets induce \(P_6\), while **138 of 2,002** five-vertex subsets induce \(P_5\).

**Exact evasion certificate.** For each cop multiset \(C\) in \(H+x\), take \(W(C)=V(H)\setminus N[C]\). All 91 rows are nonempty. The histogram `row size : number of rows` is `2:18, 3:52, 4:4, 5:4, 6:12, 8:1`, totaling 308 safe states. For every such state \((C,r)\) and every legal simultaneous move \(C\to D\), direct enumeration verified \(N_H[r]\cap W(D)\ne\varnothing\): **11,820 successor checks, no exceptions**. Thus the initial safe set is already a fixed point. On the full leaf graph, the unrestricted two-cop fixed-point totals were \(514\to472\to406\to400\), with at least two survivors per row. But \(x,ab,ab'\) dominate the full graph, so three cops win.

| Component \(H\) | Nonempty gateway masks tested | Legal masks | Defeat two cops |
|---|---:|---:|---:|
| Petersen | 1,023 | 261 | 0 |
| 12-vertex \(H\) above | 4,095 | 290 | 6 |
| 13-vertex core | 8,191 | 504 | 0 |
| Graph II | 131,071 | 1,338 | 6 |

The **complete census through order 11** found no qualifying component through order 9, only Petersen at order 10, and only Petersen with one true or false twin at order 11. The census used the graph atlas through order 7, then enumerated corner-free graphs rooted at a maximum-degree vertex and restored dominated vertices. All **975** legal masks on the three qualifying graphs cleared in at most three fixed-point deletion rounds. Consequently, any \(P_6\)-free counterexample must satisfy **\(|V(G)|\ge\Delta(G)+13\)**: guarding a maximum-degree vertex must leave a robber component of order at least 12 outside its closed neighborhood.

The six failures on the 12-vertex example are exactly the six stars of \(F\). Neither this component nor Graph II defeats three cops in the rooted search, even allowing repeated gateway types. If every gateway fails the two-cop test, distinct types are forced adjacent by \(P_6\)-freeness. Start all three cops at \(v\), then move two to any gateway \(x\) of type \(M\). For every remaining robber position \(r\in H\setminus M\), enumeration found \(p,q\in M\) with \(N_H[r]\subseteq M\cup N_H[p]\cup N_H[q]\). Moving to \(x,p,q\) covers every reply in \(H\); \(x\) guards the other gateway types and \(p\) guards every copy of type \(M\). Thus these seeds refute **keeping the guard fixed**, not the conjectured three-cop bound.
