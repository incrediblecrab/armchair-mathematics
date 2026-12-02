REPORT:
**No counterexample exists in the specified five-packet family for \(m=4,7,10\).** Across all 199,680 parameter choices, every order contained a blue ordered \(\mathrm{AP}_\ell\). The minimum longest blue path exceeded the avoidance cutoff \(2m\) by 3, 6, and 10 vertices, respectively.

| \(m\) | \(N\) | \(\ell\) | Parameter choices | Minimum longest blue AP | One minimizer: \(a\), packet order, reversal bits | Blue \(\mathrm{AP}_\ell\) copies in that minimizer |
|---:|---:|---:|---:|---:|---|---:|
| 4 | 20 | 9 | 30,720 | 11 | `1, 01423, 00001` | 411 |
| 7 | 35 | 15 | 92,160 | 20 | `2, 02341, 00000` | 129,480 |
| 10 | 50 | 21 | 76,800 | 30 | `1, 01243, 10001` | 569,958,930 |

Packets are numbered from zero; reversal bits follow the displayed packet order. The search used every unit \(a\bmod N\), all \(5!\) packet permutations, and all \(2^5\) reversal masks. It evaluated the directed recurrence by increasing edge span and took the maximum only over initial edges \(i<j\), as the paper’s path starts at its least vertex. An independent embedding count on the three displayed orders found respectively 21, 161, and 8,008 blue paths at the reported maximum, and zero one vertex longer.

The red graph is triangle-free in every order: a red triangle’s three clockwise gaps would sum to at least \(3d=N+1\), but they sum to \(N\). Thus it is specifically blue-path avoidance that fails. This rules out the tested hypothesis, not other orders or colourings, and does not prove Conjecture 4.22.
