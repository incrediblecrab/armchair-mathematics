REPORT:

No counterexample was found. Across 98 primes \(p=24k+1\), **not one of the 392 blocks reached \(S_\omega\ge 3k\)**. Thus every tested prime was ruled out by too few incidences, even before accounting for repeated hits.

| Primes \(p\equiv1\pmod{24}\) tested | Count | Nonresidues | Incidences \(S\) | Distinct hits \(D\) | Survivors \(U\) |
|---|---:|---:|---:|---:|---:|
| \(5000<p\le12000\) | 88 | 365436 | 192455 | 149629 | 215807 |
| First ten above \(50000\), through \(51193\) | 10 | 253884 | 130109 | 101697 | 152187 |

For each block, I enumerated the \(3k\) roots of \(Y^{3k}-\omega\) and evaluated every row through \(r=12k\) by Bonnet’s recurrence. Since the roots are simple, counting zeros with repetition gives \(S_\omega\), and counting distinct roots hit gives \(D_\omega\). The closest any prime came to the four-block threshold was \(p=5209\): its block counts were \((354,351,349,356)\) against a requirement of \(651\) **in each block**.

Above \(50000\), the closest was \(p=51001\), with counts \((3257,3300,3269,3312)\) against \(6375\) per block. An explicit survivor is \(c=7\):
\[
7^{25500}\equiv-1\pmod{51001},\qquad
\prod_{r=0}^{25500}Q_r(7)\equiv27241\pmod{51001}.
\]
The product was checked separately using the scaled recurrence for \(r!Q_r(7)\).

The surplus-incidence hypothesis looks unpromising in these ranges: even the best individual block attained only \(149/244\) of its required incidence count. The evidence favors Conjecture 1.7 but does not prove it.
