REPORT:

**None of the six shortened quaternary Lee syndrome graphs is distance-regular.** Exact BFS reached the full group in every case. All three \(m=7\) graphs have diameter 5 and first fail regularity in shell 3; all three \(m=8\) graphs have diameter 4 and first fail in shell 2. Thus no graph qualifies for an interior-margin calculation.

Each row gives two vertices in the same shell \(j\) about zero. The number after each arrow is the exact number of neighbors in shell \(j-1\); the unequal counts certify the failure.

| \(m\) | \(h\) | Valency | \(j\) | First vertex \(\to\) count | Second vertex \(\to\) count |
|---:|---:|---:|---:|---|---|
| 7 | 0 | 254 | 3 | \((1,1,2)\to249\) | \((1,0,1)\to252\) |
| 7 | 2 | 248 | 3 | \((1,4,1)\to231\) | \((1,0,1)\to240\) |
| 7 | 5 | 192 | 3 | \((1,0,50)\to78\) | \((1,0,22)\to120\) |
| 8 | 0 | 510 | 2 | \((0,1,2)\to2\) | \((2,1,2)\to4\) |
| 8 | 2 | 504 | 2 | \((0,1,4)\to2\) | \((2,1,2)\to4\) |
| 8 | 6 | 384 | 2 | \((0,1,64)\to2\) | \((2,1,128)\to4\) |

To reproduce the certificates, use \(\alpha=X\) modulo \(X^7+X+1\) or \(X^8+X^4+X^3+X^2+1\), respectively. A triple denotes \((r,(x,y))\), with field elements encoded as integers whose bit \(\ell\) is the coefficient of \(\alpha^\ell\). For each mask \(2^h\le t<2^m\), the two neighbors are \((r+1,x+t,y+xt)\) and \((r-1,x+t,y+xt+t^2)\), with the first coordinate modulo four and the others in the field. BFS from \((0,0,0)\) gives the shells; counting these neighbors in the preceding shell gives the table.

This rules out the six tested graphs as counterexamples. It does not settle the endpoint conjecture.
