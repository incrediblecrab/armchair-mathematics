REPORT:

**No counterexample.** Across all 42 five-split windows, 40 matched the best product size \(M=\max_i P_i\); none exceeded it. The two exceptions were the window \(\{3,4,5,6,7\}\) for \((p,q)=(2,3)\): it fell short by 94 sets at slack 14 and by 188 at slack 15. Every tested family with **no common canonical split** was strictly below \(M\).

The table gives the exact deficit \(M-|\mathcal F|\) for the best such no-common-split family. Entry \(k\), starting at \(k=0\), uses splits \(k,\ldots,k+4\). For slacks 13 and 15, respectively, both \(M\) and **every deficit** were exactly twice the corresponding slack-12 and slack-14 entries.

| Slack | \((p,q)\) | \(M\) | No-common-split deficits by window |
|---:|:---:|---:|:---|
| 12 | (2,2) | 8,649 | 845, 811, 845 |
| 12 | (2,3) | 12,364 | 1,528, 1,562, 1,742 |
| 12 | (3,3) | 16,900 | 2,478, 2,415, 2,478 |
| 14 | (2,2) | 35,898 | 3,013, 2,880, 2,880, 3,013 |
| 14 | (2,3) | 52,360 | 5,448, 5,239, 5,448, 7,514 |
| 14 | (3,3) | 73,060 | 9,212, 8,926, 8,926, 9,212 |

I counted each literal set in its exact split-membership mask. With \(h=\lfloor s/2\rfloor\), split \(i\) accepts a set precisely when it omits at most \(i\) of the first \(p+2i\) coordinates and takes at most \(h-i\) of the last \(q+2(h-i)\). Each split count agreed with \(P_i\). I summed the window histograms over all 81 maximal pairwise-intersecting mask collections. This is exhaustive: extending a collection to a maximal one cannot decrease its count or create a common split that was absent before. Common splits were checked over **all** canonical indices, not just the five in the window.

The closest mixed family was at \((n,p,q)=(16,2,2)\), on splits \(1,\ldots,5\). Starting from the split-3 product, delete the 928 sets belonging only to split 3 within the window, and add the 117 belonging to all four other splits but not split 3. The result has \(8,649-928+117=7,838\) sets, exactly 811 short. Thus pairwise sharing without a common split does occur, but it does not beat a product anywhere in the prescribed search.
