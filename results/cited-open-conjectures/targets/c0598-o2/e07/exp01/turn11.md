REPORT:

No order-22 counterexample was found for \(k=6\). The stationary-guard hypothesis holds in both branches left by the supplied reductions: every candidate contains an induced \(P_6\), or three cops win with one guarding \(v\). Combined with the earlier exclusions, any finite \(k=6\) counterexample must have **at least 23 vertices**. This does not settle the conjecture.

| \(\Delta(G)\) | \(|H|\) | Nonisomorphic cores | Degree-legal single masks | Keep \(H+x+v\) \(P_6\)-free | Also resist two mobile cops |
|---:|---:|---:|---:|---:|---:|
| 6 | 15 | 540 | 545,229 | 12 | 0 |
| 7 | 14 | 29 | 140,281 | 17 | 8 |

At degree six, the enumeration included **524 folded cores** and 16 fold-free cores. All 12 path-compatible attachments lost the exact confined game: the robber could move or pass in \(H\), while both mobile cops could use \(H,x,v\). Adding further attachments cannot undo those wins while \(v\) is guarded.

At degree seven, the eight resistant masks occurred on just two cores. Here mask \(X\) denotes \(\sum_{i\in X}2^i\), using zero-based graph6 vertex order.

- `M@Q?wxdXdQtSsTsi?` had masks \(199,793,3114,5440,10880,12340\). Every mask meets \(\{5,7,8\}\), whose vertices have residual degree capacities \(2,1,1\). Thus **at most four attachments** fit, even allowing repeated masks; seven are required. The path test is stronger: seven pairs survived, but all 16 degree-legal edge completions of the four possible triples contained an induced \(P_6\).
- `M??HiidpbpvIugyo?` had masks \(15392,15408\). Both contain vertex 10, whose residual capacity is one, so **no pair** fits.

No full attachment collection survived to require an unrestricted three-cop evasion test.
