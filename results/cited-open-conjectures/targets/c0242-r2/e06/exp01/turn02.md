REPORT:
No counterexample. For every odd \(n\) from 8193 through 32767, neither six selected weights in three reflected pairs nor six jumps in three reflected pairs can attain deficit four. The prime bound settled 4,641 sizes; the search covered both families at all 7,647 remaining sizes.

| Family | Radii hashed | Eligible \((a,b)\) pairs | Matches with \(c>b\) in the first coordinate modulo \(2^{61}-1\) |
|---|---:|---:|---:|
| Six selected weights, \(N=n\) | 78,973,785 | 48,392,643 | 0 |
| Six jumps, \(N=n-1\) | 78,966,138 | 47,400,566 | 0 |

For \(a<b<c\), cancellation of both odd moments forces \(V(b)=V(a)+V(c)\): only \(b^2\) can be a weighted average of the other two squared radii. In particular, \(W(b)-W(a)=W(c)\) must hold over the integers and therefore modulo \(2^{61}-1\). No triple passed even that necessary condition in any of the three search bands, so there was no candidate requiring a forward-difference certificate. This rules out the hypothesis in the tested range, not other profiles or larger sizes.
