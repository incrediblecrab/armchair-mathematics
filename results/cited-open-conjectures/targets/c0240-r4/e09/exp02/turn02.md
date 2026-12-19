REPORT:
No counterexample. At \(n=23\), the principal family \(P=\{S:B\subseteq S\}\) was the **unique** optimum in every one of the 27,414 tested pools.

| \(B\) | Outsider construction | Pools tested | Range of \(\lvert O\rvert\) | Principal sets containing only the unshifted copy | Exact optimum |
|---|---|---:|---:|---:|---:|
| \([0,6]\cup[10,14]\) | Three of five nonzero shifts | 26,334 | 0–316 | 1,098 | 2,048 |
| \([0,5]\cup[11,15]\) | Fano lines on seven of the nine specified shifts | 1,080 | 128–640 | 1,790 | 4,096 |

The matching certificate is direct. Every outsider lacks the unshifted copy of \(B\), so it conflicts with **every** principal set whose full translate mask is \(\{0\}\). In every pool those principal sets outnumber the outsiders. Pairing the two lists in bitmask order therefore gives a saturating matching, proving \(\nu=|O|\) exactly.

Even one outsider costs all 1,098 or 1,790 of those principal sets. Thus any family using an outsider falls short of \(|P|\) by at least **782** in the five-shift test and **1,150** in the Fano test. Shared losses cannot rescue these trades. The optimum densities are exactly \(2^{-12}\) and \(2^{-11}\) within the tested pools; the general conjecture remains unresolved.
