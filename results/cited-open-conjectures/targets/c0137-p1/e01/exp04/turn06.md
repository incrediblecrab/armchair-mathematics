REPORT:

No counterexample. Exact computation settled all 92 towers with \(q\) an odd prime other than \(5\) through \(491\), for **every** \(a,b\ge0\), not just the seeds. With \(t=5^a q^b\), the non-cyclotomic part of \(\Phi_{5qt}+\Phi_{10qt}\) is:

- **\(q=3\):** exactly \(2\), since \(E_3(y)=\Phi_{12}(y)\) and every root of \(\Phi_{12}(x^{2t})\) is a root of unity.
- **Every prime \(7\le q\le491\):** the entire sum \(2E_q(x^{2t})\), irreducible in \(\mathbb Q[x]\) of degree \(4(q-1)t\).

**Certificate for the proposed seed \((505,1010)\).** Direct construction gave \(\Phi_{505}(x)+\Phi_{1010}(x)=2E_{101}(x^2)\). Write \(E_{101}(y)=y^{100}T(y+y^{-1})\). Encoding coefficient \(i\) as bit \(i\), the reduction \(F=T\bmod 2\) is `0x1204c96da4db6fa20204c9797d`. The exact residues satisfy
\[
z^{2^{100}}\equiv z\pmod F,\qquad
\gcd(F,z^{2^{20}}-z)=\gcd(F,z^{2^{50}}-z)=1.
\]
This certifies that \(T\) is irreducible of degree \(100\). Since \(T(0)=-3\) and \(T(2)=1\), it has a real root \(r\in(0,2)\); \(r^2-4<0\) is not a square in \(\mathbb Q(r)\). Thus \(E_{101}\) is irreducible of degree \(200\). It is not cyclotomic: its linear coefficient vanishes, ruling out squarefree indices, while its nonzero coefficients at exponents \(3\) and \(5\) rule out nonsquarefree indices.

For \(E=E_{101}\), the following simple roots modulo primes certify all three power tests:

| \(s\) | \(p\) | \(u\) | \(E(u)\bmod p\) | \(E'(u)\bmod p\) | \(u^{(p-1)/s}\bmod p\) |
|---:|---:|---:|---:|---:|---:|
| 2 | 7 | 3 | 0 | 4 | 6 |
| 5 | 151 | 11 | 0 | 66 | 64 |
| 101 | 1213 | 655 | 0 | 187 | 878 |

Each root lifts by Hensel’s lemma, embedding \(\mathbb Q(\alpha)\) into \(\mathbb Q_p\) with \(\alpha\) reducing to \(u\). The last column is never \(1\), so \(\alpha\) cannot be an \(s\)-th power in its field. Capelli’s criterion now gives irreducibility of \(E_{101}(x^{2t})\) for the whole tower: \(2,5,101\) are the only possible prime divisors of \(2t\), and \(4\nmid 2t\).

The same three power obstructions were found for every other nonconstant tower tested. The search timed out during \(q=499\), so that tower is unresolved. The proposed route is ruled out throughout the completed range; this supports, but does not prove, Nicol’s conjecture.
