REPORT:

**No counterexample was found.** Transfer-matrix enumeration produced a simple \(2n\)-cycle over \(\mathbb F_8\) for every odd \(n\) from 3 through 21. Together with the paper’s lower bound, characteristic-two lifting, and known power-of-two cases, this gives **\(g(D(k,8))=g_k\) for every \(2\le k\le38\)**. It does not settle the conjecture outside these cases.

The exhaustive \(\mathbb F_4\) calibration reproduced both target counts. At \(n=11\), 768 pairs \((d,\delta)\) gave 416 candidate matrices, of which **154** peeled to \(I\). At \(n=13\), 3,072 pairs gave 1,508 matrices, of which **286** peeled to \(I\).

The table gives the first \(\mathbb F_8\) witness at each length. Each digit of \(c\) encodes \(a_0+2a_1+4a_2\) for the element \(a_0+a_1t+a_2t^2\), with \(t^3=t+1\); spaces only group digits. Counts are through the first hit, not exhaustive totals.

| \(n\) | Normalized weight word \(c\) | \(h\) | \((d,\delta)\) pairs tried | Matrices peeled |
|---:|:---|---:|---:|---:|
| 3 | `451` | 6 | 2 | 1 |
| 5 | `42251` | 6 | 3 | 1 |
| 7 | `66666 71` | 2 | 20 | 5 |
| 9 | `26666 6631` | 4 | 1 | 1 |
| 11 | `24132 73333 1` | 2 | 24 | 7 |
| 13 | `62465 61665 771` | 3 | 10 | 7 |
| 15 | `44671 67233 26351` | 1 | 9 | 3 |
| 17 | `42222 22222 22222 51` | 6 | 2 | 5 |
| 19 | `44744 56126 36144 2351` | 7 | 15 | 13 |
| 21 | `27751 27511 44262 36613 1` | 2 | 83 | 52 |

**Direct certificate from (1).** For each row, set \(w_1=1\) and \(w_{i+1}=(c_iw_i)^{-1}\) for \(i<n\). Starting at the zero edge, change endpoint colors alternately, left first, using \(w_1,\ldots,w_n\), then \(hw_1,w_2/h,hw_3,\ldots,hw_n\). Recover the changed endpoint’s coordinates in increasing order from (1), imposing \(l_1=l_2\) and \(r_1=0\). Every row returned to the zero edge with exactly \(n\) distinct vertices per side and \(2n\) distinct edges, at both \(k=2n-4\) and \(k=2n-5\) whenever \(k\ge2\). **All 11,520 coordinate residuals were zero.** At the largest length alone, that was 1,554 checks at \(k=38\) and 1,512 at \(k=37\).

The matrix search is promising for constructing cycles: even at \(n=21\), only 52 candidate matrices needed peeling. No tested length exhausted without a hit.
