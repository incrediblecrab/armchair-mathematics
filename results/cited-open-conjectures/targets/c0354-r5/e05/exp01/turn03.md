REPORT:

No counterexample. At both parameter choices, **every nonempty trade in all 32 tested pools made the anchor-free product smaller**, even when incumbents were deleted only if they conflicted with a selected outsider. The largest pool had 17 types, so no pool was truncated.

| \((n,p,q)\) | Best product | Anchor-free size | Gain needed to win | Best trade deleting all of \(D\) | Best nonempty trade deleting only actual conflicts |
|---|---:|---:|---:|---:|---:|
| \((13,2,2)\) | 968 | 966 | +3 | \(6-47=-41\), size 925 | \(1-32=-31\), size 935 |
| \((14,2,3)\) | 1300 | 1296 | +5 | \(5-48=-43\), size 1253 | \(1-38=-37\), size 1259 |

The search ranked 29,521 and 32,815 distinct pair-generated deletion sets \(D\), respectively, and tested the 32 smallest seed deficits in each case. There is also a simple exclusion certificate for those pools: **total outsider weight minus the cheapest individual conflict neighborhood** was at most \(-10\) and \(-7\), respectively. Any nonempty selection adds at most that total weight and must pay for at least one such neighborhood. Thus even ignoring conflicts *between* outsiders cannot produce a gain in these pools.

The best trades can be replayed using types \((u,W,c)\), with bit 0 of \(W\) representing the first middle point:

- **\((13,2,2)\), split \(i=2\):** Add \((0,49,0),(0,49,1),(0,113,0),(0,177,0),(0,305,0)\). The deletion list is \((u,13+u+64j,c)\) for \(u\in\{1,2\}\): take \(c=0\) for \(j=0,\ldots,6\), \(c=1\) for \(j\in\{0,1,2,4\}\), and \(c=2\) only for \((u,j)=(1,0)\). For the best actual-conflict trade, add only \((0,113,0)\) and delete only the listed types with even \(j\).
- **\((14,2,3)\), split \(i=1\):** Add \((0,121,0),(0,122,0),(0,123,0),(1,123,0)\). The deletion list is \((u,h+128j,3-\operatorname{popcount}(j))\): take \(u=0\), \(h\in\{5,6,7\}\), \(j=0,\ldots,3\); also take \(u=1\), \(h=7\), \(j=1,2,3\). For the best actual-conflict trade, add only \((0,121,0)\) and delete only the listed types with \(h\ne5\).

Expanding each of these four families into subsets and checking every pair, including self-pairs, gave minimum intersection **2** and maximum union **11**. The trades are valid; they lose on cardinality. This rules out the proposed gains in the tested pools, not in untested pools or at slack 9 generally.
