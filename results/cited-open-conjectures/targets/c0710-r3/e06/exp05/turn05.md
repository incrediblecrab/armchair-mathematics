REPORT:

No counterexample occurs for either seed among the 1,025 odd multipliers \(1\le k\le2049\) in any seed-containing window of length 57 or 222. The benchmark counts are 12 and 24, so a strict win requires 13 and 25 squares, respectively.

| Curve | Window length | Multipliers surviving the \(p\le47\) sieve | Positive slopes among survivors |
|---|---:|---:|---:|
| E1 | 57 | 150 | 88 |
| E1 | 222 | 212 | 127 |
| E2 | 57 | 115 | 74 |
| E2 | 222 | 169 | 112 |

Every 57-term survivor also survived at 222 terms. On each curve, \(k=1\) gives the inadmissible slope \(0\). **Every other survivor had exactly four squares in every tested window**: offsets \(\{0,1,2,4\}\) on E1 and \(\{0,1,3,7\}\) on E2. I computed the slopes exactly as \(\lambda=u/v\) with \(v=H^2>0\), so testing \(v^2+nuv=H^2(v+nu)\) reduces to testing \(v+nu\) for squareness. Independently, intersecting further residue masks excluded every nonseed offset for these survivors by \(p=173\) on E1 and \(p=163\) on E2.

The \(k=3\) controls recovered \(\lambda=120/49\) and \(120\). Each attained exactly 11 squares in its best 57-term window and 22 in its best 222-term window. Thus the deep-multiple hypothesis is exhausted in the specified range; the computation does not decide the conjecture outside it.
