REPORT:

The fractional-cover hypothesis is false at \(n=9,10,11\), and the same obstruction rules it out for every \(n\ge5\). This is **not** a counterexample to Kalai’s conjecture.

Take the fan \(F=\{v_0v_j:2\le j\le n-2\}\). Any triangulation chord-disjoint from \(F\) has no diagonal incident to \(v_0\), so its triangle at \(v_0\) forces the ear \(v_1v_{n-1}\). Thus any two possible partners of \(F\) share that chord: a chord-disjoint clique containing \(F\) has at most two members. The fan itself has just two ear tips, \(1\) and \(n-1\). Its partner has at most \(\lfloor n/2\rfloor\) ear tips, since consecutive tips would require crossing chords. Together they cover at most \(2+\lfloor n/2\rfloor<n\) tips for every \(n\ge5\).

| \(n\) | Triangulations | Chord-disjoint partners of \(F\) | Maximum tips covered by a fan-partner pair | Ear-complete cliques containing \(F\) |
|---:|---:|---:|---:|---:|
| 9 | 429 | 132 | 6 | 0 |
| 10 | 1430 | 429 | 7 | 0 |
| 11 | 4862 | 1430 | 7 | 0 |

At \(n=9\), exhaustive enumeration found 6,080 ear-complete chord-disjoint cliques of size three and 1,404 of size four, giving 292 distinct orbit columns. Every column has zero in the fan-orbit row. The **exact infeasibility certificate** for all three tested sizes is \(y=-1\) on the fan orbit and \(0\) elsewhere: \(y^\top A=0\), but \(y^\top b=-n\) because the orbit contains \(n\) fans. No choice of weights can satisfy the coverage equations.
