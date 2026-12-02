REPORT:

No counterexample occurs among the **60 prescribed words**. All **6,760 positive-degree coefficients** of \(\Omega(t)=|\mathrm{ShPP}_{\lambda/\mu}(t-1)|\) are strictly positive. In particular, the target statistic \(L=[t]\Omega(t)=(h-1)!Q(0)\) stays positive at every tested size.

| Blocks \(k\) | Words | Cells \(m\) | Positive-degree coefficients tested | Smallest \(L\) |
|---:|---:|---:|---:|---:|
| 2 | 4 | 56 | 224 | \(163003/10082638800\) |
| 3 | 8 | 81 | 648 | \(45269717/204537992287200\) |
| 4 | 16 | 106 | 1,696 | \(1130007818549/360987601593489726240\) |
| 5 | 32 | 131 | 4,192 | \(6665918890082377/147783360512852783438920200\) |

For the specified starter `UUU UUBDED UUEDBD`, the longest chain has **11 cells**. Its first five counts \(\Omega(1),\ldots,\Omega(5)\) are \(1,\ 20412,\ 86305716,\ 121203491292,\ 73526303292750\). Exact interpolation of the degree-45 quotient \(Q\) gives \(L=142643/8822308950\). For every word, the interpolated polynomial matched one additional Pfaffian evaluation, and direct transfer between adjacent content diagonals agreed at \(t=1,2,3,4\).

The alignment change is detectable: at each \(k\), all words have the same diagonal sizes, yet two have height 10 and the rest have height 11. The minimum linear coefficient drops by roughly a factor of 70 per added block, but it never changes sign. This rules out the proposed counterexample mechanism **for \(2\le k\le5\)**; the decrease alone is not evidence of a later crossing, and the general conjecture remains unresolved.
