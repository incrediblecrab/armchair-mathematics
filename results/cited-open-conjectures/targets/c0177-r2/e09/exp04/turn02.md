REPORT:
Both cycle-plus-transposition Petersen lift families are \((1,1,2,3)\)-packing colourable for **every \(n\ge3\)**. Neither placement yields a counterexample; the general question remains unresolved.

The exact SAT enumeration found 10 jointly attainable port-profile pairs for the ordinary block \(L\), and 215 and 250 for the exceptional block \(D\) in the KG and spoke placements, respectively. For both placements, \(T_D\) contains all 64 entries of \(T_L\). Writing \(k=n-2\), the Boolean product \(T_DT_L^k\) has **8 nonzero diagonal entries** for each of \(k=1,2,3\). Since \(T_L^4=T_L^3\), this covers every larger \(n\). The seam test is exact: for each radius \(r\), the capped nearest-colour distances \(p,q\) must satisfy \(p+1+q>r\). No path of length at most three can cross two seams, since the terminals within each block are at distance at least four.

**Explicit colouring certificate.** Choose the seed of the same parity as \(n\), then append the indicated pair of sheet words until there are \(n\) sheets. Digits `0,1,2,3` have radii `1,1,2,3`. Each seed and its append pair are closed transfer walks at the same boundary profile \((0,1,1,1)\), so the pair can be repeated arbitrarily.

| Placement | 3-sheet seed | 4-sheet seed | Append pair |
|---|---|---|---|
| KG | `1212310100 0001201013 0000111232` | `1212310100 1000111232 0201301011 0000111232` | `1130120100 0000111232` |
| Spokes | `1013010021 0101321100 0301221100` | `0103111200 1210320011 0103100112 0301221100` | `1031011002 0301221100` |

KG words use vertex order `12 13 14 15 23 24 25 34 35 45`. Spoke words list outer positions 0–4, then their corresponding inner positions 0–4, with inner edges of step two. In both placements the oriented \(e\)-edge advances one sheet modulo \(n\), and \(f\) swaps sheets 0 and 1.
