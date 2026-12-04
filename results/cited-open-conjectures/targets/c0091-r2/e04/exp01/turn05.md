REPORT:

**No counterexample.** Across all 128,433 connected double-cover masks of the 143 rejected bases whose covers have order at least 20, exactly 120,520 admitted a verified proper 2-homogeneous colouring with at most four colours. The other 7,913 contained `FFqbG` as a subgraph and therefore admitted no such colouring with any number of colours.

| Cover order | Rejected bases | Masks | Admitted ≤4 | Contained `FFqbG` |
|---:|---:|---:|---:|---:|
| 20 | 3 | 189 | 189 | 0 |
| 24 | 1 | 127 | 120 | 7 |
| 28 | 5 | 1,275 | 1,200 | 75 |
| 32 | 20 | 10,220 | 9,631 | 589 |
| 36 | 114 | 116,622 | 109,380 | 7,242 |
| **Total** | **143** | **128,433** | **120,520** | **7,913** |

These are spanning-tree-normalised masks, not counts up to graph isomorphism. Four-colour witnesses were checked against edge properness and the exact two-neighbour-colour rule, either directly or by matching verified witnesses on both ends of each join. The `FFqbG` exclusion was checked independently by exhausting all partitions of its seven vertices: none was proper and satisfied the rule at every degree-three vertex. Those vertices retain their entire neighbourhood in any cubic supergraph.

**The hypothesis is exhausted for simple cubic bases through order 18.** The remaining rejected base, \(K_4\), has covers of order 8, already settled by the census. Every base that admitted four colours passes its colouring to every cover because the covering map is bijective on each open neighbourhood. Thus a double-cover counterexample over a simple cubic base would need base order at least 20 and cover order at least 40. The general question remains open.
