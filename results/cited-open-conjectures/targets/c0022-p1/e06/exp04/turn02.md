REPORT:
All three Lee lifts fail distance-regularity at distance four. In each graph, two vertices at distance four from zero have **8 and 4** neighbors, respectively, at distance three. None is a counterexample to the endpoint conjecture; equation (2) does not apply to them.

Write \(s_j=s_{\alpha^{89j}}\) for \(0\le j<23\), using the lift parameter \(\gamma\) in each row. The reduced columns have binary rank 12 and exactly 506 weight-eight relations. Enumerating all \(2^8\) signings of each relation gave the following certificates. In each row the two expressions are equal in \((\mathbb Z/4)^{12}\) and define the same vertex \(x\).

| \(\gamma\) | Octads with a vanishing signing | Vanishing signings | First expression for \(x\) | Second expression for \(x\) |
|---|---:|---:|---|---|
| \(0\) | 31 | 62 | \(-s_0+s_1+s_2-s_3\) | \(-s_{14}+s_{16}+s_{19}-s_{22}\) |
| \(1\) | 11 | 22 | \(-s_0-s_3+s_4+s_{11}\) | \(s_{16}+s_{17}-s_{18}-s_{19}\) |
| \(\alpha\) | 16 | 32 | \(-s_0-s_1-s_2+s_3\) | \(-s_5-s_6+s_8-s_{13}\) |

For the comparison vertex take \(y=2s_0+2s_1\) in every lift. Exact breadth-first enumeration from zero with steps \(\{\pm s_j\}\) gave shell sizes \(1,46,1035,15180\) through radius three. Neither \(x\) nor \(y\) occurred in those shells, and their displayed four-step expressions put both at distance exactly four. Testing all 46 possible last steps \(t\), the steps with \(x-t\) in shell three were exactly the eight signed terms displayed in its row. For \(y\) they were exactly \(s_0,-s_0,s_1,-s_1\). Thus no lift has a well-defined intersection number \(c_4\), which rules out this construction without a spectral calculation.
