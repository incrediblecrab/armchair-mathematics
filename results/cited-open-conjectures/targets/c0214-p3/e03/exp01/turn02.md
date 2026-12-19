REPORT:

No connected interval with largest outer part 9 or 10 has a negative or zero linear coefficient. The exact search rules out a counterexample in this range.

| Largest outer part | Intervals tested | Empty | Disconnected, \([t]\Omega=0\) | Connected, \([t]\Omega>0\) | Least connected \([t]\Omega\) |
|---:|---:|---:|---:|---:|---:|
| 9 | 68,068 | 256 | 22,646 | 45,166 | \(128/109395\) |
| 10 | 260,338 | 512 | 92,772 | 167,054 | \(128/230945\) |

In each row, the unique minimizer was the full staircase \(\lambda=(k,k-1,\ldots,1)\), \(\mu=\varnothing\). The minimum decreased from \(k=9\) to \(k=10\) but stayed positive. The search evaluated \(\sum_{j\ge1}(-1)^{j-1}C_j/j\) by integer arithmetic with common denominator \(\operatorname{lcm}(1,\ldots,55)\). At the two minima, independent finite differences of filling counts reproduced all 45 and 55 strict-chain counts, respectively.

Combined with the earlier search through largest part 8, this makes \(L=\log Z\) entrywise nonnegative on the entire staircase \((10,9,\ldots,1)\). Since \([t^r]\Omega_{\lambda/\mu}(t)=(L^r)_{\mu,\lambda}/r!\), this rules out negative coefficients **in every degree** for \(\lambda_1\le10\). Any counterexample must have \(\lambda_1\ge11\); the general conjecture remains open.
