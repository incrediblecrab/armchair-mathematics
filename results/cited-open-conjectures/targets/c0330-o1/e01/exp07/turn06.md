REPORT:

**No counterexample was found for \(k=4\), \(s\ge4\), and odd \(m=n-s\ge5\).** The strongest obstruction was local: for every missing edge \(xy\), \(N(x)\cap N(y)\) must contain an \(s\)-clique, because every edge of \(K_s\vee P_4\) belongs to a \(K_{s+2}\). Even the arrays that passed this test failed saturation.

The strict edge screen was \(2|E(\overline G)|>(m+1)(m-3)\), using \(\operatorname{sat}(m,P_4)=(m+3)/2\). For survivors, I enumerated four-vertex paths and computed the largest clique adjacent to every path vertex by weighted row-to-column matching and fringe-clique enumeration. I repeated the test after adding missing edges, including centers that use the added edge.

| Search | Exact result |
|---|---|
| Diagonal banks, \(n\le24\): two cliques of orders 1–5 per bank, or an independent part of order 2–12 | 30,405 arrays; 76,984 below-bound array/\(s\) pairs; none passed the common-clique test. |
| \(3\times3\) rook arrays with cells \(\varnothing,K_1,2K_1,K_2,K_2\cup K_1,K_4\) | 287,665 arrays; 1,315,773 below-bound pairs. Exactly 12 passed the common-clique test; all 12 were \(K_s\vee P_4\)-free but not saturated. |
| Universal-free rook arrays, \(n\le22\), cell clique number at most 3: up to seven occupied cells in \(4\times4\), or any \(3\times3\) support | 81 support types; none admitted a below-bound filling meeting the necessary clique bounds. |
| Two paired banks with leg orders at most 4, optional clique anchor of order 1–3, and two or three colored fringe components on at most eight vertices | 286 below-bound cases passed the fringe-local screens; 28 passed all common-clique tests. All 28 were free but not saturated. |
| Universal-free colored multipartite cores, \(4\le s\le10\), \(s\) to \(s+2\) parts, up to nine extra core vertices and twelve fringe vertices | Ten incidence representatives survived preliminary screens; all ten failed the common-clique test. |

For universal-free paired banks with colors constant on each leg, an optional uniformly colored clique anchor, and at least two \(P_1,P_2,P_3\), or triangle fringe components, the search also went beyond the fixed size cutoffs. Charging the fringe incidences needed by each bank’s missing edges left 195 core parameter choices. Only one could cover the required incidences within the edge budget even before enforcing compatibility between components; none passed the combined screens.

**Rebuildable near miss:** \(G=K_4\vee(2K_2\cup K_1)\) has \(n=9\) and 28 edges against the conjectured 30. Its maximum center size over all four-vertex paths is 3. Adding any of the four edges between the two \(K_2\)'s raises that maximum to 4; adding any of the four edges from the singleton leaves it at 3. Thus exactly four of its eight missing edges fail saturation.

The weighted-rook construction looks unpromising in the tested ranges. These results do not settle larger unrestricted arrays or the conjecture.
