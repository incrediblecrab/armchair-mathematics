REPORT:

**No counterexample among the 16 primes selected for the strongest terminal-rank coverage.** Across the four bands, the maximum fraction of nonresidues killed by \(Q_m\) fell from \(39/1070\) to \(56/2144\), \(80/4304\), and \(102/8324\) (about \(3.64\%\) down to \(1.23\%\)). Even at \(p=2141\), the strongest case, **596 of 1070** nonresidues survived every rank. More than half survived at each of the 16 primes.

For the first 64 primes above each \(2^b\), I computed \(D_p=\gcd(Q_m,X^m+1)\) in factored form: \(X^m+1\) has exactly the nonresidues as simple roots, so I retained each linear factor \(X-c\) for which the Rodrigues polynomial \(Q_m(c)\) vanished. The table gives the top four primes per band by \(\deg D_p/m\). “Lower hits” counts roots of the **quotient** killed at some \(r<m\), without double counting. The final columns give the least surviving nonresidue \(c\) and its certificate \(A=\prod_{r=0}^{m}Q_r(c)\bmod p\).

| \(b\) | \(p\) | \(\deg D_p/m\) | Lower hits | Survivors | \(c\) | \(A\) |
|---:|---:|---:|---:|---:|---:|---:|
| 11 | 2141 | 39/1070 | 435 | 596 | 3 | 905 |
| 11 | 2441 | 38/1220 | 477 | 705 | 3 | 661 |
| 11 | 2081 | 30/1040 | 402 | 608 | 6 | 243 |
| 11 | 2309 | 33/1154 | 470 | 651 | 3 | 1915 |
| 12 | 4289 | 56/2144 | 846 | 1242 | 7 | 2863 |
| 12 | 4241 | 54/2120 | 828 | 1238 | 3 | 4169 |
| 12 | 4259 | 52/2129 | 835 | 1242 | 2 | 1874 |
| 12 | 4421 | 45/2210 | 890 | 1275 | 14 | 993 |
| 13 | 8609 | 80/4304 | 1735 | 2489 | 3 | 7838 |
| 13 | 8501 | 75/4250 | 1725 | 2450 | 7 | 312 |
| 13 | 8291 | 70/4145 | 1654 | 2421 | 2 | 5962 |
| 13 | 8741 | 63/4370 | 1770 | 2537 | 7 | 7868 |
| 14 | 16649 | 102/8324 | 3294 | 4928 | 3 | 11264 |
| 14 | 16931 | 103/8465 | 3338 | 5024 | 2 | 12576 |
| 14 | 16901 | 101/8450 | 3330 | 5019 | 3 | 12710 |
| 14 | 16481 | 98/8240 | 3214 | 4928 | 12 | 6303 |

Each witness can be checked from just \((p,c)\): verify \(c^m=-1\bmod p\), start with \(q_0=q_1=1\), and iterate the Legendre recurrence
\[
(r+1)q_{r+1}=(2r+1)c^{\,r\bmod 2}q_r-rq_{r-1}\pmod p.
\]
Then \(q_r=Q_r(c)\). I independently computed the displayed products using \([z^r](1-2cz+cz^2)^m=c^{\lceil r/2\rceil}Q_r(c)\pmod p\). Every product is nonzero. **Terminal-rank coverage looks unpromising as a counterexample selector in these bands**; the computation supports the conjecture at the 16 finalists, not at every odd prime.
