REPORT:

No counterexample was found. The CRT construction does force \(T_k=0\), but even when the prefix covers **every degree slot with no repeats**, roughly 60% of the nonresidues can still survive through \(r=n=(p-1)/2\).

For \(k=5\), I tested all 33 primes \(p\le 50{,}000\) in the prescribed class \(p\equiv211\pmod{840}\). None had a repeated prefix hit. The slot loss \(D_5-I_5\) was 0 for 10 primes, 2 for 16, and 4 for 7. Among the 10 perfect prefixes, the full survivor fraction \(W_n/n\) ranged from exactly \(2512/4235\) at \(p=25411\) to \(4338/7175\) at \(p=43051\).

| \(k\) | \(p\) | \(\deg\gcd(Z^n+1,Q_r)\), \(r=2,\ldots,k\) | \(W_k\) | \(I_n\) | \(W_n\) | Least survivor \(c\) | \(\prod_{r=0}^n Q_r(c)\bmod p\) |
|---:|---:|:---|---:|---:|---:|---:|---:|
| 5 | 21211 | 1, 1, 2, 2 | 10599 | 5327 | 6397 | 2 | 13746 |
| 6 | 25411 | 1, 1, 2, 2, 0 | 12699 | 6597 | 7536 | 3 | 9588 |
| 8 | 330331 | 1, 1, 0, 0, 0, 1, 1 | 165161 | 83269 | 99947 | 3 | 115172 |

There is an **unavoidable loss starting at \(k=6\)**. The primitive cubic proportional to \(Q_6\) is \(231Z^3-315Z^2+105Z-5\), with discriminant square class \(2\). Since \(p\equiv3\pmod8\), its discriminant is a nonresidue: the cubic cannot split, so at least two of its three slots are lost. For \(k\ge7\), row 7 likewise has nonsquare discriminant class \(330\), costing two more slots. At \(k=8,\ p=330331\), the actual loss was 12 of 16 slots, with no prefix repeats.

The counts use \(H=Z^n+1\): each prefix incidence count is a gcd degree, and \(W_n\) counts the linear factors of \(H\) never hit. For an independent check of the largest case, \(3^{165165}\equiv-1\pmod{330331}\). Starting with \(q_0=q_1=1\) and iterating \((r+1)q_{r+1}=(2r+1)3^{r\bmod2}q_r-rq_{r-1}\) gives the nonzero product \(115172\) in the table. The evidence favors the conjecture for these primes and makes perfect prefix signs look unpromising as a route to a counterexample; it does not prove the conjecture.
