REPORT:
No counterexample exists at either target for primitive progressions whose step has at most five distinct prime factors. In this class, the exact maxima are **12 squares at \(N=57\)** and **13 at \(N=70\)**, both attained by \(1+24i\).

| Span \(H\) | Target | Steps \(q>1\) retained | Integral coprime pair seeds \((q,m,g)\) | Seeds meeting target |
|---:|---:|---:|---:|---:|
| 56 | 13 squares | 10,316 | 56,758 | 0 |
| 69 | 14 squares | 20,428 | 153,687 | 0 |

The exclusion has no assumed cutoff on \(q\). At either target, more than eight roots force two into the same class modulo \(d\), so their difference \(md\) satisfies \(d^2\le Hq\). For steps with at most five distinct prime factors, the largest prime-power factor is at most \(D^2/q\le4H\). For every retained step, the search enumerated every admissible \(m\) and gap \(g\), recovered the smaller root \(u=(gq/(md)-md)/2\), and tested every span-\(H\) window containing that pair by exact integer square roots. The omitted unit step has at most \(1+\lfloor\sqrt H\rfloor\) squares, even counting zero.

The benchmark’s square indices at \(N=57\) are \(0,1,2,5,7,12,15,22,26,35,40,51\); at \(N=70\) it adds exactly \(57\). Thus the divisor hypothesis succeeds as an exclusion: a counterexample at either length would require **at least six distinct primes in the normalized step**. The unrestricted conjecture remains undecided.
