REPORT:

All eight orders \(50\le n\le57\) closed. The unique minimizing tree up to isomorphism is \(C(9,n-18)\) at each order. No positive-defect bucket remains unresolved, and no counterexample is nominated. The witnessing-edge screen succeeds, but the proposed deletion-mass bound alone does not.

Let \(B=2^{84}\). The exact gap certificate is \(L\le B\,g_n\le L+2\). The rival column is a certified lower bound for \(B\,g\) over **all other balanced comets**, including the path. The last two columns count surviving positive-defect bucket pairs, not trees.

| \(n\) | \(L\) | Rival lower bound | Deletion bound | With Schur bound (4.8) |
|---:|---:|---:|---:|---:|
| 50 | 473520144383 | 488707904247 | 76 | 0 |
| 51 | 167414652560 | 184714225483 | 60 | 0 |
| 52 | 59190018047 | 69815414891 | 54 | 0 |
| 53 | 20926831569 | 26387746497 | 56 | 0 |
| 54 | 7398752255 | 9164144539 | 57 | 0 |
| 55 | 2615853945 | 3054714845 | 80 | 0 |
| 56 | 924844031 | 1018238281 | 84 | 0 |
| 57 | 326981742 | 339412760 | 59 | 0 |

The exhaustive screen used the strict cutoff \(U=(L+3)/B\). After deleting a limb’s Perron maximum, the residual forest has at most \(t\) edges outside the remaining handle, where \(t\) counts off-path vertices not adjacent to the maximum. That budget bounds both the residual radius and the distance-two count in (4.8). Transferring the resulting mass bound to each attachment root excluded every positive-defect pair. Among broom pairs, exact radius and resolvent tests left **14 cuts** for ranked root isolation: eight winners and six strict losses, all balanced comets.

The deletion bound’s shortfall is real, not a rounding artifact. At \(n=50\), take two copies of \(v_0,\ldots,v_{15}\), attach nine leaves to each \(v_{15}\), and join \(v_0\) of the first copy to \(v_1\) of the second. The limb radii are identical, so radius separation is zero. Even with exact path transfer, the coupling lower bound from deletion lies between \(876g_{50}/1000\) and \(877g_{50}/1000\); (4.8) instead certifies coupling at least \(1225U/1000>U\), rejecting the tree. Thus the stronger mass estimate resolves a case that finer radius isolation alone cannot.
