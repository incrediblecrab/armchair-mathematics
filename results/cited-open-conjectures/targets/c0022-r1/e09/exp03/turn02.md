REPORT:

No counterexample exists in the specified range. The exhaustive search found 205 nonlinear Gray-image quotients with all \(2n\) signed steps distinct and nonzero. **None was distance-regular.** All 153 quotients of diameter at least five already failed the exact spectral test.

| \(n\) | Cyclic ideals | Index \(\le 65{,}536\) | Nonlinear Gray image | Full valency \(2n\) | Exactly \(d+1\) eigenvalues | Distance-regular |
|---:|---:|---:|---:|---:|---:|---:|
| 15 | 243 | 145 | 92 | 83 | 2 | 0 |
| 21 | 729 | 216 | 145 | 122 | 0 | 0 |

The spectral test compared the BFS diameter with the number of distinct eigenvalues \(2n-2w\), enumerating every dual Lee weight \(w\). At \(n=21\), every tested graph had at least \(d+4\) distinct eigenvalues. At \(n=15\), the two spectral passes were related by coordinate reversal. Both had diameter four and dual Lee weights \(\{0,8,12,16,20\}\).

**Exact rejection certificate for the two spectral passes.** Build one as the additive Cayley graph on
\[
\mathbb F_2[t]/(t^2+t+1)\ \times\ \mathbb Z_4[t]/(t^4+3t^3+2t^2+1)
\]
with steps \(\pm(t^j,t^j)\) for \(0\le j<15\). The vertices \((0,2)\) and \((0,1+t)\) are both at distance two from zero. Their neighbor counts in layers \(1,2,3\) are respectively \((2,4,24)\) and \((2,12,16)\). Thus \(a_2\) is not constant. Replacing the quartic by its reciprocal gives the other pass, with the same obstruction.

This rules out the hypothesis for both lengths through the stated index cutoff. It does not settle the endpoint conjecture in general.
