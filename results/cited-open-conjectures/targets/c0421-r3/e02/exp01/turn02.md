REPORT:
**No counterexample to Conjecture 1.7 exists among the 9,591 odd primes \(p\le100{,}000\).** Every prime in that range had a surviving nonresidue. The stronger hypothesis \(I<n\) held for all 429 odd primes \(p\le3{,}000\); above that cutoff the search stopped at the first survivor, so it did not test the incidence bound.

For \(n=(p-1)/2\), the roots of \(Z^n+1\) are exactly the \(n\) nonresidues, each simple. Thus counting every pair \((c,r)\) with \(s_r=r!Q_r(c)=0\bmod p\) gives \(I\) exactly, while counting each \(c\) only at its first zero gives the number of distinct hits.

| Extremum over \(p\le3{,}000\) | \(p\) | \(n\) | Incidences \(I\) | Distinct hits | Survivors |
|---|---:|---:|---:|---:|---:|
| Maximum \(I/n=13/15\) | 61 | 30 | 26 | 16 | 14 |
| Minimum survivor fraction \(=1/3\) | 13 | 6 | 4 | 4 | 2 |

Both extrema were unique. The pooled incidence ratio \(\sum I/\sum n\) decreased across the bands \(3\)–\(100\), \(101\)–\(1{,}000\), and \(1{,}001\)–\(3{,}000\): respectively \(346/517\), \(22410/37462\), and \(144574/258717\). The strict bound looks promising, but this trend does not prove it.

For exact survivor certificates, put \(F_n(c)=\prod_{r=0}^n Q_r(c)\). At the two extrema, \(c=6\) gives \((c^n,F_n(c))\equiv(-1,45)\pmod{61}\) and \((-1,1)\pmod{13}\). At the largest prime tested, \(p=99991\), \(c=11\) gives \((11^{49995},F_{49995}(11))\equiv(-1,27862)\pmod{99991}\). In each pair, the first entry certifies nonresiduosity and the second certifies that no row vanishes.
