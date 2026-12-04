REPORT:

No counterexample was found. Every one of the 2,106 primes \(13\le p\le18433\), and 41 selected larger primes, had a nonresidue surviving through \(m=(p-1)/2\). The evidence favors Conjecture 1.7, without proving it. The critical-square-shell strategy looks unpromising: even when the character bound exactly exhausted the excess degree, **more than 99% of nonresidues survived the prefix** in every larger shell tested.

For \(k=\lceil\sqrt m\rceil\le96\) in the scan, the filter \(M_{2k}>h\) ruled out prefix coverage at 533 primes. Exact root counts ruled it out at all 1,573 remaining primes. For \(97\le k\le384\), I tested every prime with \(h=M_{2k}\), 40 in total. Their smallest prefix survivor fraction was \(13741/13868\), at \(p=27737\). Across all 40 prefixes, only 14 root hits were repeats: the main loss was that most polynomial degrees yielded no nonresidue root in the first place.

Three tight shells were counted exactly through the full cutoff. Here \(I_m\) counts root hits with repetitions, \(S_r\) counts survivors through rank \(r\), and \(W=\prod_{r=0}^{m}Q_r(c)\bmod p\).

| \(p\) | \((k,h=M_{2k})\) | \(m\) | \(S_{2k}\) | \(I_m\) | \(S_m\) | Witness \((c,W)\) |
|---:|---:|---:|---:|---:|---:|---:|
| 27737 | (118, 56) | 13868 | 13741 | 7202 | 8244 | (3, 20569) |
| 50441 | (159, 61) | 25220 | 25067 | 13188 | 14951 | (14, 15445) |
| 97459 | (221, 112) | 48729 | 48487 | 24706 | 29421 | (2, 39564) |

Each witness can be rebuilt by checking \(c^m=-1\bmod p\), setting \(q_0=q_1=1\), and iterating \(r q_r=(2r-1)b_rq_{r-1}-(r-1)q_{r-2}\bmod p\), with \(b_r=c\) for even \(r\) and \(1\) for odd \(r\). The Legendre recurrence gives \(q_r=Q_r(c)\), and each listed product is nonzero. In all three cases even \(I_m<m\): the ranks did not produce enough hits to cover the nonresidues, even before accounting for repeats.
