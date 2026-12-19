REPORT:

No counterexample. For all 24 primes \(19\le p\le127\), the search covered 1,723,403 eligible unordered exponent triples, or 52,504 classes after common multiplication by units modulo \(p-1\). **No class had \(D\le p\), or even \(D=p+1\).** Here \(D\) is the number of distinct one-dimensional subspaces determined by point differences.

| Tested primes | Exact minimum \(D\) | An attaining exponent triple |
|---|---:|---|
| \(p\equiv1\pmod3\) | \(p+2\) | \((1,1+k,1+2k)\), \(k=(p-1)/3\) |
| \(p\equiv2\pmod3\) | \((3p+1)/2\) | \((0,1,(p+1)/2)\) |

The search merged projective orbits of chord directions. For each prime, the minimum was independently checked by enumerating every point pair for the displayed triple and normalizing each difference by its first nonzero coordinate. Nonplanarity was checked using the origin and the points at \(t=1,g,g^2\): for a primitive root \(g\), the frame determinant is a nonzero Vandermonde determinant on \(g^a,g^b,g^c\).

The closest family is the known three-line near-miss in different coordinates. Its nonzero points are \(t(1,t^k,t^{2k})\). The three values of \(t^k\) give three independent lines, each carrying a multiplicative coset of size \(k\). Within-line chords give three directions; each pair of lines gives exactly \(k\) more, since the ratios of two cosets form one coset. Thus \(D=3+3k=p+2\) exactly.

The diagonal-orbit route is exhausted in the tested range. The evidence favors the conjecture but does not settle it for other sets or larger primes.
