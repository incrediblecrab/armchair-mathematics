REPORT:
No counterexample exists in the tested primitive family \(q=120120P\): for odd prime powers \(P\) coprime to \(120120\), no progression beats the benchmark at \(N=57\) or \(210\). At \(N=57\), the exclusion also covers every coprime \(P\) with two or three distinct prime factors. There was no height cutoff.

| \(N\) | Distinct primes in \(P\) | Benchmark \(Q(N;24,1)\) | Reconstructed configurations | Most squares in a window containing one |
|---:|---:|---:|---:|---:|
| 57 | 1 | 12 | 36 triples | 4 |
| 210 | 1 | 23 | 291 triples | 6 |
| 57 | 2 | 12 | 5,672,523 pairs | 4 |
| 57 | 3 | 12 | 934,378 pairs | 4 |

For prime-power \(P\), the roots occupy at most two classes modulo \(P\). A win would put at least 7 roots in one class at \(N=57\), or 12 at \(N=210\). Taking alternate roots from that class gives three index spans totaling at most 56, or five totaling at most 209. Thus some triple has span at most 18 or 41, respectively. All such triples were reconstructed; none had \(q>116{,}400{,}000\).

For two or three prime factors, 13 roots force a pair in the same class modulo \(P\). Its positive roots differ by \(2kP\); at index gap \(d\le56\), the smaller root is \(x=120120d/(4k)-kP\). Positivity forces \(k^2P<1{,}681{,}680\), making the enumeration exhaustive. In fact, the pair result gives a global upper bound of **4** squares for two prime factors and **8** for three: exceeding either bound forces a repeated class, and no window containing such a pair had more than four squares.

The four-square bound for two prime factors is attained above the priority cutoff. With \(P=1349=19\cdot71\), \(q=162041880\), and \(a=35557369\), the exact \((i,\sqrt{a+iq})\) pairs for \(0\le i<57\) are \((0,5963),(1,14057),(17,52823),(47,87473)\). This family is ruled out as a source of a counterexample at the stated lengths; the unrestricted conjecture remains unresolved.
