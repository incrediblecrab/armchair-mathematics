REPORT:

No counterexample exists in the tested family for \(k=2\) or \(k=3\). The exact maximum fractional chromatic number is strictly below the conjectured bound in both exhaustive searches.

| \(k\) | Face length | Eligible labeled assignments | Eligible symmetry classes | Maximum \(\chi_f\) | Gap below bound |
|---:|---:|---:|---:|---:|---:|
| 2 | 7 | 36,954 | 408 | \(31/13\) | \(5/2-31/13=3/26\) |
| 3 | 9 | 731,764 | 6,656 | \(41/18\) | \(7/3-41/18=1/18\) |

**The same construction uniquely maximizes \(\chi_f\) up to symmetry at both parameters.** Choose two opposite icosahedron vertices. Their neighborhoods form two disjoint pentagons. Replace each of the ten pentagon edges by a private path of length \(2k+1\), leaving every other edge unchanged. Give the ten pentagon vertices weight 2 and every other vertex weight 1. Conditioning on all 4,096 terminal subsets and optimizing each path exactly gave \((w(V),\alpha_w)=(62,26)\) and \((82,36)\), respectively. Explicit \((31:13)\)- and \((41:18)\)-colorings, checked on every edge, attain those weighted lower bounds.

The odd-girth filter was global: since every triangular face has odd assigned length and the facial boundaries span the cycle space, subdivision preserves the parity of every core cycle. Checking every odd core cycle shorter than \(2k+3\) therefore sufficed. For every surviving symmetry class, both primal and dual terminal-LP certificates were verified after clearing denominators. The gap narrows from \(k=2\) to \(k=3\), but this hypothesis is ruled out at both parameters; the general conjecture remains unresolved.
