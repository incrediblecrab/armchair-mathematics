REPORT:
None of the four primes is a counterexample. **No row covered an entire torus-order block containing even two nonresidues**, let alone one with \(\varphi(d)\ge16\). At every prime, the total number \(S\) of zero incidences was already below \(n=(p-1)/2\), so full coverage was impossible even before accounting for repeated hits.

| \(p\) | \(n\) | \(S\) | Distinct nonresidues hit | Repeat incidences | Survivors | Survivor \(c\) | \(\prod_{r=0}^n Q_r(c)\bmod p\) |
|---:|---:|---:|---:|---:|---:|---:|---:|
| 5039 | 2519 | 1375 | 1059 | 316 | 1460 | 13 | 3416 |
| 5879 | 2939 | 1527 | 1178 | 349 | 1761 | 29 | 994 |
| 6719 | 3359 | 1842 | 1417 | 425 | 1942 | 13 | 653 |
| 7559 | 3779 | 2058 | 1598 | 460 | 2181 | 13 | 1023 |

Each displayed \(c\) lies in the block of order \(p+1\) and satisfies \(c^n\equiv-1\pmod p\). To reproduce its certificate, start with \(q_0=q_1=1\) and iterate
\[
q_{r+1}=\big((2r+1)c^{r\bmod 2}q_r-rq_{r-1}\big)(r+1)^{-1}\pmod p
\qquad(1\le r<n).
\]
Bonnet’s recurrence gives \(q_r=Q_r(c)\), so the nonzero products certify survival through the final row.

Across **all rows combined**, the fully covered orders were \(\{3,4,5,6,24\}\), \(\{3,6,14\}\), \(\{3,6\}\), and \(\{4,5,6,9\}\), respectively. The distinction from single-row coverage matters: at \(p=5039\), all four order-24 columns were hit, but no row hit more than one of them. The predicted order-six control occurred in the final row at every prime; for \(5879\) and \(6719\) it added no new hit. The proposed large-block mechanism looks unpromising on this sample, which supports the conjecture without proving it.
