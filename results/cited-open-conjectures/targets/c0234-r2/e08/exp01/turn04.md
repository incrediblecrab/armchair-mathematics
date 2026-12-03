REPORT:

**No counterexample occurs for \(q=9\) or \(27\) at any half-length \(3\le n\le20\).** Twelve half-lengths were missing over \(\mathbb F_3\); none remained missing in either extension. Thus \(g(D(k,q))=g_k\) for both fields throughout \(2\le k\le36\). The hypothesis is dead in the tested range; the general conjecture remains open.

The exhaustive \(\mathbb F_3\) screen tested all **1,048,572** words with \(c_n=1\). The only nonzero counts were:

| Half-length \(n\) | 3 | 6 | 9 | 10 | 14 | 18 |
|---|---:|---:|---:|---:|---:|---:|
| Normalized hits | 1 | 1 | 1 | 5 | 14 | 19 |

All 41 hits were verified directly by (1) and survive in both extensions. At the first missing half-length requiring an extension search, \(n=5\), exhaustive completion gave **60** normalized hits over \(\mathbb F_9\) and **600** over \(\mathbb F_{27}\). For larger cases only existence is claimed. The completion test used the first coefficient to fix \(x+y\), checked every remaining coefficient, and retained every nonzero solution when the system was rank-deficient.

**Extension certificates.** Entries are cyclic weights in order. Encode \(a_0+a_1t+a_2t^2\) by \(a_0+3a_1+9a_2\), with digits in \(\{0,1,2\}\). Use \(t^2+1=0\) for \(\mathbb F_9\) and \(t^3-t-1=0\) for \(\mathbb F_{27}\).

| \(n\) | \(\mathbb F_9\) | \(\mathbb F_{27}\) |
|---:|---|---|
| 5 | `1 3 1 6 1` | `1 3 9 25 1` |
| 8 | Known | `1 1 3 18 21 8 25 1` |
| 11 | `1 1 1 1 1 1 3 1 1 6 1` | `1 1 1 1 1 1 3 22 24 25 1` |
| 13 | `7 4 8 5 2 6 3 7 1 5 1 1 1` | Known |
| 15 | Repeat the \(n=5\) word three times | Repeat the \(n=5\) word three times |
| 16 | Known | `6 12 11 14 15 20 21 26 26 16 13 21 8 13 11 1` |
| 17 | `2 7 6 7 4 1 7 3 1 6 2 4 2 4 7 8 1` | `17 11 24 6 1 14 13 26 7 1 3 22 17 9 16 19 1` |
| 19 | `3 3 1 7 6 3 6 4 7 7 6 2 8 1 7 8 3 4 1` | `14 19 23 14 4 26 17 18 13 4 5 5 16 10 14 1 17 22 1` |
| 20 | `8 6 5 8 4 8 6 7 6 5 8 3 5 7 3 2 1 4 8 1` | `12 18 4 21 21 9 18 4 14 1 23 6 25 3 26 18 5 8 21 1` |

The “Known” entries and \(n=4,12\) in both fields follow from the paper’s odd-characteristic divisibility result. The remaining missing half-length, \(n=7\), was already established for both fields in the supplied log.

**Direct check from (1).** For each listed word, set \(w_1=1\) and \(w_{i+1}=(c_iw_i)^{-1}\) for \(i<n\). Use \(w_1,\ldots,w_n\) as the first color increments. For even \(n\), append \(-w_1,\ldots,-w_n\). For odd \(n\), set \(h=(c_nw_n)^{-1}\) and append \(hw_j\) for odd \(j\), \(w_j/h\) for even \(j\), in order. Starting at the zero edge, change the left color first, then alternate endpoints, recovering coordinates in increasing order from (1). Every listed word, including both repeated words, returned to the zero edge with zero adjacency residuals and exactly \(n\) distinct vertices per side at both \(k=2n-4\) and \(k=2n-5\). These are simple \(2n\)-cycles, so the paper’s lower bound certifies their exact girth.
