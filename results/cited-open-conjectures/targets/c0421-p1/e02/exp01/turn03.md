REPORT:
**No counterexample was found.** The stronger inequality \(T(p)<m\) held for all 668 odd primes \(p\le 5000\) and for three targeted primes above \(100{,}000\). The largest observed ratio was \(T(61)/30=13/15\). Thus even before accounting for overlaps, the row counts guaranteed a surviving nonresidue at every tested prime.

I evaluated \(Q_r(c)\) through \(r=m\) at every nonresidue using the stated recurrence. Since \(C^m+1\) has precisely the nonresidues as simple roots, each row’s zero count is its gcd degree. Writing \(E=\sum_c\max(k(c)-1,0)\), the exact number of survivors is \(H=m-T+E\). The five highest \(T/m\) ratios were:

| \(p\) | \(T/m\) | Guaranteed survivors \(m-T\) | Repeated hits \(E\) | Actual survivors \(H\) | Highest-hit row \(r\) (hits) |
|---:|---:|---:|---:|---:|---:|
| 61 | 26/30 | 4 | 10 | 14 | 20 (4) |
| 157 | 66/78 | 12 | 24 | 36 | 52 (8) |
| 83 | 33/41 | 8 | 10 | 18 | 41 (4) |
| 41 | 16/20 | 4 | 5 | 9 | 20 (4) |
| 29 | 11/14 | 3 | 2 | 5 | 14 (3) |

The two leaders both satisfy \(p\equiv13\pmod{48}\). Among the 112 primes in that class between \(100{,}000\) and \(120{,}000\), I fully counted the three with the largest predicted combined hit fraction from rows \(m,\lfloor p/3\rfloor,\lfloor p/4\rfloor\). The table gives their **observed** counts in that row order. In each case \(c=6\) also gives an individual certificate: \(6^m\equiv-1\pmod p\), and the last column is nonzero.

| \(p\) | \(m\) | \(T\) | \(m-T\) | \(E\) | \(H\) | Three row counts | \(\prod_{r=0}^m Q_r(6)\bmod p\) |
|---:|---:|---:|---:|---:|---:|---|---:|
| 100333 | 50166 | 25496 | 24670 | 5486 | 30156 | 89, 288, 101 | 38366 |
| 105277 | 52638 | 26803 | 25835 | 5807 | 31642 | 61, 324, 115 | 99658 |
| 100957 | 50478 | 25890 | 24588 | 5598 | 30186 | 81, 258, 139 | 10315 |

The exceptional rows remained visible but did not bring \(T\) close to \(m\): even at \(p=105277\), the three contributed 500 hits against a final margin \(m-T=25835\). The pooled ratio \(\sum T/\sum m\) also fell across each successive small-prime range, from \(346/517\) for \(p\le100\) to \(102059/187837\) for \(2500<p\le5000\). **The evidence favors the stronger inequality, and hence Conjecture 1.7, but does not prove either.**
