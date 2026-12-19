REPORT:
The quadratic-sign cube yields **no counterexample**. In \(G=C_3^7\), \(D(G)=15\), so the first conjectured multiplier is \(k=5\), with target length \(15\) and sequence length \(29\). All **3,920,000** labelled character-choice/profile pairs had \(N_{15}>0\).

| Deletions from two copies per vertex | Pairs tested | Minimum \(N_{15}\) | Maximum \(N_{15}\) | Pairs attaining minimum |
|---|---:|---:|---:|---:|
| Both copies at one vertex, one at another | 1,176,000 | 13,946 | 104,728 | 360 |
| One copy at each of three vertices | 2,744,000 | 11,124 | 53,096 | 20 |

The 4,900 spanning six-character choices form 103 orbits under linear permutations preserving the quadratic sign. For each representative, the computation enumerated all \(3^8=6,561\) vectors in \(\ker_{\mathbb F_3}(1;g)\). For each profile \(m\), it summed \(\prod_x\binom{m_x}{c_x}\) over kernel vectors whose least residues satisfy \(c\le m\) and \(\sum_x c_x=15\). This counts indexed subsequences exactly.

The global minimum is reproducible with character masks \((1,2,3,4,8,12)\) and the specified quadratic sign, numbering vertices by four-bit integers with \(x_1\) the low bit. Use one copy at vertices \(3,7,11\) and two everywhere else. A separate indexed subsequence DP gives **\(N_{15}=11,124\)**. Thus the hypothesis is exhausted at the proposed parameters; the result is consistent with the conjecture but does not settle it for unrestricted sequences.
