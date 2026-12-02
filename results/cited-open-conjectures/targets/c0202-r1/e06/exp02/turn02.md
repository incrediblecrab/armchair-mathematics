REPORT:
**No counterexample.** None of the 8,102 retained mirror pairs were consecutive. In every pair, the displayed word one flip from both endpoints whose rank lay strictly inside the gap was itself a first occurrence: no rotation lowered its rank.

| \(n\) | Templates tested | Distinct pairs passing all filters | Interior one-flip words lowered |
|---:|---:|---:|---:|
| 39 | 9,520 | 1,540 | 0 |
| 45 | 19,380 | 2,608 | 0 |
| 51 | 35,420 | 3,954 | 0 |

Scanning upward from the lower endpoint \(a\), the first interior minimum was at \(a+1\) in 3,843 pairs, \(a+3\) in 4,182, and \(a+11\) in 77. These three offsets occurred at every tested length.

For an exact obstruction at \(n=39\), take `U=100001110000011111`, \(c=1\), and \(P=UcU^R\). Left shift 10 minimizes both `10P` and `01P`, giving ranks \(11{,}458{,}643{,}194\) and \(11{,}458{,}643{,}706\), respectively. The interior one-flip word has rank \(11{,}458{,}643{,}205\); the least rank among its 38 nonidentity rotations is \(12{,}800{,}623{,}957\). It therefore separates the endpoints in \(D_{39}\).

The mirror-swap hypothesis is ruled out for the specified family and filters. This is consistent with the conjecture, not a proof of it.
