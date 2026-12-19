REPORT:

**No counterexample at \(N=70\) or \(77\).** At either length, a winner would need an **even** step with \(\lvert q\rvert\ge 66{,}680{,}002\). That threshold is not a candidate progression; it is the first even step not excluded by the bound below.

| \(N\) | Benchmark \(Q(N;24,1)\) | Fixed-step candidate windows scored | Best among those windows | Best in increment search (normalized steps attaining it) |
|---:|---:|---:|---:|---|
| 70 | 13 | 301,953 | 5 | 13 (\(24,120\)) |
| 77 | 14 | 336,036 | 5 | 14 (\(24\)) |

The fixed-step result excludes **every translate** for all 22,176 specified steps. Without a repeated consecutive gap \(d\le6\), 14 hits span at least \(21+7\cdot7=70\) index units, and 15 span at least \(21+8\cdot7=77\), one too many in each case. The increment search covered both shared-root and separated pairs through \(u=10{,}000\). In the extension \(1{,}000<u\le10{,}000\), neither branch produced even five hits.

The uniform exclusion has two parts. For odd \(q\), shift the first hit to index zero and enumerate the allowed square positions modulo 256. There were respectively 16 and 24 distinct masks large enough, but **no** target-sized subset containing zero avoided a four-term arithmetic progression of indices, which would require four distinct integer squares in arithmetic progression. For even \(q\), both root increments across the repeated gap are even and at most \(\sqrt{6|q|}\). If \(|q|\le66{,}680{,}000\), each is strictly below 20,002; dividing by their common gcd therefore puts the larger normalized increment within the searched bound \(u\le10{,}000\).

The nonbenchmark tie is **\((N,a,q)=(70,1,120)\)**. Its exact index–root pairs are `(0,1), (1,11), (3,19), (7,29), (8,31), (14,41), (20,49), (29,59), (31,61), (42,71), (52,79), (66,89), (69,91)`. That is 13 hits, not the required 14. The repeated-gap search supports equality at these two lengths but does not prove it for unrestricted even steps.
