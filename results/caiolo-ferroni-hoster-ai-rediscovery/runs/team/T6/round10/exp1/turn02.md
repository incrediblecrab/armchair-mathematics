REPORT:

**No counterexample exists on the 12 tested slices.** For every simple rank-three matroid \(N\) on \(n=25,32,40\) points with \(k=3,4,5,6\) points outside a longest line, \(H^*_{N^*}\) has \(n-4\) distinct, strictly negative zeros. Every histogram had a strictly larger signed value than the two-outside-point control at **every** Eulerian separator.

I enumerated outside blocks with no repeated pair, allowing each block either no attachment or one distinct attachment on the longest line. This gave respectively **5, 12, 30, 74** realizable line-size histograms for \(k=3,4,5,6\), or 363 \((n,\text{histogram})\) cases. I computed the single-line corrections by Propositions 4.6–4.7 with integer arithmetic, checked that the triple correction was exactly minus the Eulerian \(\Gamma\)-polynomial, and verified the control identity \(H^*_{\rm control}=H^*_{U_{n-3,n-1}}-A_{n-3}\) coefficient by coefficient.

Let \(-e_i\) be the Eulerian \(\Gamma\)-zeros in order of increasing magnitude, and let \(U=\Gamma(H^*_{U_{n-3,n}})\). Each entry below gives the **exact floor** of \(10^9\min_{N,i}\Gamma(H^*_{N^*})(-e_i)/U(-e_i)\), followed by the minimizing separator index in parentheses.

| \(n\) | \(k=2\) control | \(k=3\) | \(k=4\) | \(k=5\) | \(k=6\) |
|---:|---:|---:|---:|---:|---:|
| 25 | 90505778 (1) | 199775826 (6) | 275634532 (9) | 348955404 (10) | 418184301 (10) |
| 32 | 68795141 (1) | 151238705 (7) | 210298914 (9) | 269036901 (12) | 326062288 (14) |
| 40 | 53972953 (1) | 117689802 (8) | 164007430 (10) | 211002918 (12) | 257718707 (15) |

**Exact root certificate.** Rational isolation and interval evaluation certified all 5,082 strict signs \((-1)^{i-1}\Gamma(-e_i)>0\). Each \(\Gamma\) had positive leading coefficient and degree \(g=\lfloor(n-4)/2\rfloor\). Thus it has one zero between each consecutive pair of separators and one beyond the last, accounting for all \(g\) zeros. Each lifts to two distinct negative reciprocal zeros of \(H^*\); for \(n=25\) the remaining zero is \(-1\).

The same histogram minimized **every separator individually** in each tested \(k\ge3\) slice: put all \(k\) outside points on one line through a point of the longest line, and make all remaining lines ordinary. Splitting the outside points among several lines never improved on it. The normalized minimum shrank as \(n\) increased but grew with \(k\) at fixed \(n\). This rules out H1 on the requested slices and supports Conjecture 7.3 without proving it in general.
