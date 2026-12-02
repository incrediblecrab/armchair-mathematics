REPORT:

**No counterexample among the 1,166 primes \(p\equiv5\pmod8\) in \(16384<p<65536\).** For every prime tested, at least one of the first five probe pairs contained a nonresidue \(c\) with \(Q_r(c)\ne0\) for every \(0\le r\le(p-1)/2\).

Each column counts primes for which **both signs** were hit for every \(j=1,\ldots,k\). Direct evaluation at the true cutoff \(m=(p-1)/2\) agreed with the Gaussian sieve at every step.

| Prime interval | Tested | \(k=1\) | \(k=2\) | \(k=3\) | \(k=4\) | \(k=5\) | \(k=8\) |
|---|---:|---:|---:|---:|---:|---:|---:|
| \((16384,32768)\) | 407 | 60 | 10 | 3 | 0 | 0 | 0 |
| \((32768,65536)\) | 759 | 136 | 26 | 5 | 1 | 0 | 0 |

The only prime passing four pairs was \(p=55213\). Taking \(i=12187\), with \(i^2\equiv-1\pmod p\), the first zero rows for \((+j^2i,-j^2i)\) were respectively \((4586,18007)\), \((9202,20475)\), \((14109,7550)\), and \((5606,18404)\). But **both fifth-pair probes survived**. Writing \(B(c)=\prod_{r=0}^{27606}Q_r(c)\), the exact certificates modulo \(55213\) are
\[
(c,\ c^{27606},\ B(c))=(28610,-1,13613),\qquad (26603,-1,40887).
\]
The \(-1\) entries certify nonresiduosity; the nonzero products certify that no required row vanishes.

Thus the paired-probe sieve ruled out every prime in these intervals without a full nonresidue scan. The evidence favors Conjecture 1.7 here, but does not settle it for other primes.
