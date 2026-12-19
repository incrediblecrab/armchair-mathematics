REPORT:

**No counterexample:** all 1,928 coefficients tested were strictly positive, covering both \(t=15m-479\) and \(t=15m+5\) for every \(61\le n\le1024\), with \(m=5n\).

I computed each \(B_j(t)\) by the ascending integer recurrence and final second difference. Since \(w_3=15m+6\) exceeds both tested degrees, \(B_0+B_2-B_1\) is the exact coefficient of \(P_n\), not a lower bound. Both families attained their smallest tested coefficient at \(n=61\):

| Offset | \(t\) | Exact minimum coefficient |
|---:|---:|---:|
| \(-479\) | 4096 | `2363633365263518415086744191777274589732697189473198691702477129` |
| \(+5\) | 4580 | `22317905191936234598800433438547367892571557366930120540848482629618` |

The loss-to-gain ratio \(B_1/(B_0+B_2)\) decreased strictly at every successive \(n\) for each offset. Even in the closest case, \((n,t)=(61,4580)\), the gain exceeded \(10^{11}\) times the loss; at \(n=1024\) it exceeded \(10^{54}\) times the loss for both offsets. These two degree families look unpromising as sources of a counterexample. The computation does not settle the conjecture.
