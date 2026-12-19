REPORT:

No counterexample exists with \(\lambda_1\le 9\). The exact computation certifies **every coefficient** of \(\lvert\mathrm{ShPP}_{\lambda/\mu}(t-1)\rvert\) as nonnegative throughout this range, not just the linear coefficient of the compact shapes.

| Bound on \(\lambda_1\) | Proper intervals | Negative \([t]\) | Zero \([t]\) | Positive \([t]\) | Compact intervals with ≥2 diagonal cells | Least compact \([t]\) |
|---:|---:|---:|---:|---:|---:|---:|
| 8 | 24,054 | 0 | 6,990 | 17,064 | 312 | \(461/180180\) |
| 9 | 91,866 | 0 | 29,636 | 62,230 | 1,722 | \(1453/1225224\) |

The linear coefficient vanished **exactly for disconnected shapes** among proper intervals. The proposed 22-cell seed \((8,7,5,4,3,2)/(4,2,1)\) has linear coefficient \(167/60060>0\). Requiring at least three diagonal cells left 104 and 736 compact intervals, respectively, without changing either minimum.

For the certificate, I computed \(L=\sum_{k\ge1}(-1)^{k-1}N^k/k\) using integer arithmetic after clearing denominators. Threshold sets of a weak filling with entries \(0,\ldots,t-1\) give a chain of \(t\) inclusions from \(\mu\) to \(\lambda\), so its counting polynomial is the \((\mu,\lambda)\) entry of \((I+N)^t=\exp(tL)\). Both computed matrices \(L\) were entrywise nonnegative; hence so is every coefficient matrix \(L^j/j!\). The compact minimum decreased at bound 9, but the exhaustive results support the conjecture and leave only \(\lambda_1\ge10\) open for a counterexample.
