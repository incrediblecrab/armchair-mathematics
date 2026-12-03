REPORT:

No counterexample among the **11,908** tested unions on signed Lagrangians. None was both distance-regular and of diameter at least five. This rules out the hypothesis at the specified ranks and union sizes, not the endpoint conjecture in general.

| Rank \(m\) | Unions tested | Disconnected | Connected, not distance-regular | Distance-regular |
|---:|---:|---:|---:|---:|
| 4 | 511 | 1 | 508 | 2 |
| 5 | 2,047 | 1 | 2,044 | 2 |
| 6 | 8,191 | 1 | 8,188 | 2 |
| 9 | 1,159 | 1 | 1,158 | 0 |

I computed integer neighbor counts on the \(2(m+1)\) states indexed by intersection codimension and determinant sign, then tested whether those counts were constant within each graph-distance shell. The priority rank-nine relations reached diameter five, but **both signed rank-two graphs failed at shell two**. For positive rank-two adjacency, states \((1,+)\) and \((2,-)\) had respectively \(4{,}882{,}800\) and \(40\) neighbors in shell one. For negative rank-two adjacency, states \((1,+)\) and \((2,+)\) had \(4{,}882{,}800\) and \(14{,}648{,}310\). Thus neither graph has a well-defined \(c_2\) intersection number. Adding either signed rank-one relation to either graph already broke uniformity in shell one.

At each exhaustively tested rank \(m=4,5,6\), the only distance-regular survivors were the complete graph and the complete graph minus the matching of opposite signs on each Lagrangian. The latter has diameter two, \(\theta_1=0\), cosine sequence \((1,0,-1)\), and scores \(R_1=1,\ R_2=2\). No survivor had an eligible interior distance.
