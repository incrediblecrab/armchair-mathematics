REPORT:

**No counterexample.** The proposed symmetry produced circuits at all four half-lengths over \(\mathbb F_4\). Every one of the 710 matching-polynomial hits passed a direct check against (1). Together with the paper’s lower bound, these circuits establish the exact girths below.

| \(n\) | Dimensions \(k\) | Girth \(g(D(k,4))\) | Half-words tested after parity filter | Hits \(Q=z^n\) | Witness half-word \(a\) | \(h\) |
|---:|:---|---:|---:|---:|:---|---:|
| 21 | 37, 38 | 42 | 29,524 | 82 | `1123111113` | 1 |
| 25 | 45, 46 | 50 | 265,720 | 128 | `112121321131` | 3 |
| 27 | 49, 50 | 54 | 797,162 | 260 | `1111223211131` | 3 |
| 29 | 53, 54 | 58 | 2,391,484 | 240 | `11111123111112` | 2 |

**Reconstructing the certificates.** Read \(2=\omega\), \(3=\omega+1\), where \(\omega^2=\omega+1\). From a listed half-word form \(c=(a_1,\ldots,a_m,a_m^2,\ldots,a_1^2,1)\). Set \(w_1=1\) and \(w_{i+1}=(c_iw_i)^{-1}\) for \(1\le i<n\). The first \(n\) color increments are \(w_1,\ldots,w_n\); the next \(n\) are \(hw_j\) for odd \(j\) and \(w_j/h\) for even \(j\), in order. Start at the zero edge and alternate changing the left and right endpoint, starting left, without restarting the alternation at the midpoint. After adding each increment to the endpoint’s color, recover its coordinates in increasing order from (1), setting \(l_1=l_2\) as soon as \(l_2\) is known and keeping \(r_1=0\).

For every hit, the final edge was the zero edge, all cyclic adjacency residuals were zero, and each side had exactly \(n\) distinct vertices at **both** listed dimensions. Thus the witnesses are simple cycles, not merely closed walks. The search was exhaustive within the proposed symmetry class: the minimum numbers of nonunit half-word entries were respectively \(3,5,5,3\), attained by the displayed witnesses. The symmetry hypothesis succeeds in all four cases; the general conjecture remains undecided.
