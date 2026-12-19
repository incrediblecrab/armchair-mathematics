REPORT:
**No counterexample through top length 60.** Among 45,174 maximal-endpoint pairs in affine \(G_2\) with the specified tops, exactly eight had zero defect at the bottom and positive defect above. All eight had a positive upward reflection image that was **not** maximal, but each also had exactly **three literal maximal upward neighbors of defect one**, at least two of them covers.

| Top length bound | Non-double-maximal tops tested | Endpoint pairs | Zero-defect bottoms | Zero with positive defect above | Failures |
|---:|---:|---:|---:|---:|---:|
| 24 | 40 | 877 | 317 | 0 | 0 |
| 40 | 125 | 8,157 | 1,640 | 4 | 0 |
| 60 | 297 | 45,174 | 5,820 | 8 | 0 |

Two exact computations agreed: one counted coroot strings and tested finite-part equality; the other enumerated full-group subword ideals and tested directly whether \(yx^{-1}\) was an affine reflection. The positive-witness test used Bruhat order independently of adjacency. This includes nonmaximal witnesses because defect is constant on each right coset below a maximal top.

**Exact record of the eight cases.** Write \(m(p)\) for the maximal lift of \(p\) in simple-coroot coordinates, with \(\alpha_1\) short. The only tops requiring detection were \(w=m(-k,-3k)\), of length \(10k+5\), for \(k\in\{2,3,4,5\}\). Each had two such bottoms. For the first bottom, the table gives a positive witness that is not a literal neighbor and the **complete** list of literal maximal upward neighbors below \(w\). Every point denotes its maximal lift. The six string counts are in direction order \((1,0),(0,1),(1,3),(2,3),(1,1),(1,2)\); their sum is \(d_w\).

| Role | Point | Six string counts | \(q_w\) |
|---|---|---|---:|
| Bottom | \((k-1,3k-2)\) | \((k+1,3k,2k,k,4,3k)\) | 0 |
| Witness | \((k-2,3k-3)\) | \((k+2,3k+1,2k,k+1,4,3k-2)\) | 1 |
| Neighbor | \((k-1,-1)\) | \((2k,3k,k+1,k,3k,4)\) | 0 |
| Neighbor | \((k+1,3k)\) | \((k+1,3k-2,2k,k+2,4,3k+1)\) | 1 |
| Neighbor | \((1-k,1)\) | \((2k,3k,k+1,k,3k+1,4)\) | 1 |
| Neighbor | \((-k,1-3k)\) | \((k,3k+1,2k,k+1,4,3k)\) | 1 |
| Neighbor | \((1-2k,2-3k)\) | \((k+1,4,k,2k,3k,3k)\) | 0 |

For the **second bottom**, \(m(k-1,-1)\), the computed record has a compact description: keep the same top, replace each table point \((a,b)\) by \((a,3a-b)\), and swap count entries \(1\leftrightarrow3\) and \(5\leftrightarrow6\). Drop the first neighbor row: its transformed point is the first bottom, now **downward**. The four remaining neighbor rows are exhaustive, and the transformed witness is \(m(k-2,-3)\).

Thus the proposed obstruction occurs in all eight cases—a reflection reaches the positive witness’s coset without reaching its maximal lift—but it never hides positivity from all literal maximal neighbors. This rules out the hypothesis through the requested bounds, not at arbitrary length or in general.
