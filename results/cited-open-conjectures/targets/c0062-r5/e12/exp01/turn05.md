REPORT:

**No counterexample on the requested grid.** Across all 58,282 dominated four-row to five-row transitions tested, the full polynomials had **51,150,885 positive coefficients and no negative coefficients**.

| Size | \(k\) | Polynomials | Positive coefficients |
|---:|---:|---:|---:|
| 24 | 5 | 11,010 | 5,902,275 |
| 27 | 5 | 23,636 | 16,393,365 |
| 27 | 9 | 23,636 | 28,855,245 |

Every polynomial had gapless support and leading coefficient \(1\) at \(D=k\,n(\lambda')+n(\mu)\). For an explicit interior check, \(\lambda=(13,7,5,2)\), \(\mu=(8,6,5,4,4)\), \(k=9\) gave support \([63,1034]\) and
\[
[t^{549}]C_{\lambda\mu}=33186830331743783962645017639304.
\]

I used normalized Macdonald horizontal-strip branching and isolated each target in increasing order of its fifth part. The computation used no degree cutoff: after clearing denominators, the recurrence residuals vanished modulo \(2^{256}\), and every residual coefficient had absolute value below \(2^{168}\), certifying exact equality. Before the search, all 820 size-16, \(k=3\) control pairs matched an independent vertical-Pieri computation **at \(t=2\)**.

This rules out a counterexample on these three grids and favors the displayed conjecture. It does not prove positivity outside them or test the separate dual statement.
