REPORT:
**No counterexample.** None of the 160,611 eligible unequal-totient pairs with at least two exceptional nodes had a monic degree-eight divisor with constant term 1 after removing the full cyclotomic part.

Using the supplied resultant bounds, I enumerated all pairs with \(h(n),h(m)<194\), plus the additional pairs \(m=np^a\) with \(h(m)<420\). For each eligible pair I computed \(C=\gcd(S,x^{|\varphi(n)-\varphi(m)|}-1)\) over \(\mathbb Q\) before reducing \(R=S/C\) modulo 2.

| Exact outcome | Pairs |
|---|---:|
| \(\deg R\le 8\); no unit octic can be a proper divisor | 122 |
| No monic octic with constant term 1 divides \(R\bmod 2\) | 92,177 |
| Modular octics exist, but every admissible lift dies | 68,312 |

The 68,312 surviving pairs gave **151,086** pair–divisor incidences modulo 2. At each lift from \(2^t\) to \(2^{t+1}\), I tested every correction \(F\mapsto F+2^tU\) with \(\deg U<8\) and \(U(0)=0\), including branches from repeated modular factors. I pruned only by the coefficient bounds and the necessary divisibilities \(F(\pm1)\mid S(\pm1)\). No branch reached modulus 4096, which exceeds twice the coefficient bound 1792; no search hit its cap.

Together with the logged exclusion for zero or one exceptional node, this closes the **unequal-totient unit-octic case** under the stated bounds. It supports Nicol’s conjecture but does not establish irreducibility in higher degrees.
