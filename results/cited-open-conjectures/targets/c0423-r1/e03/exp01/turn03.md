REPORT:
Every integer \(2\le n\le 100{,}000{,}000\) is represented by \(P\), including all 37,714,286 targets above 1,000,000 in the eight remaining residue classes modulo 21. **The largest minimum \(|x|\) is 33**, attained by exactly two targets, both \(1\bmod 21\):

| \(n\) | \((x,y,z)\) | Exact summands of \(P(x,y,z)\) |
|---:|---|---|
| 52,456,321 | \((33,-3991,-2248)\) | \(5{,}478+39{,}818{,}207+12{,}632{,}636\) |
| 78,164,836 | \((-33,-1834,5282)\) | \(5{,}412+8{,}407{,}973+69{,}751{,}451\) |

With \(A(k)=k(5k+1)/2\), the 12,649 eligible \(A\)-values yielded exactly 33,094,039 distinct pair sums up to the bound. Shifting those sums by \(2A(x)\) covered 86,788,185 targets already at \(|x|\le2\), and all but the two above at \(|x|\le30\). For each of those two targets and every \(-32\le x\le32\), independent factorization found a prime \(q\equiv3\bmod4\) of odd valuation in \(20(n-2A(x))+1\), ruling out every smaller \(|x|\).

The finite hypothesis is verified. Any counterexample must exceed 100,000,000; the evidence favors Sun’s conjecture but does not prove it.
