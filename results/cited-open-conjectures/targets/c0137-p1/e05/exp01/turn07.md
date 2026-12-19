REPORT:

**No counterexample was found. The computation rules out an irreducible non-cyclotomic sextic unit factor of \(\Phi_n+\Phi_m\) for every \(n,m>1\) with \(\varphi(n)\ne\varphi(m)\), without an index cutoff.** This closes the proposed sextic search, not Nicol’s conjecture.

The exhaustive catalogue contained **550 sextics**. The odd-divisor Möbius product gives \(\sum_{d\text{ odd}}\arcsin((71/100)^d)<\pi/2\), so every \(\Phi_n\) has positive real part on \(|z|\le71/100\). A candidate sextic has three conjugate pairs whose moduli have product \(1\); consequently every root lies in \(71/100<|z|<10000/5041\). Forward and reciprocal Newton-sum bounds, exact Schur tests, real-root counts, and irreducibility tests gave the 550 nonreciprocal candidates in that annulus.

For \(n,m\ge3\), the all-index exclusion proceeded in three steps:

| Sextics excluded | Exact obstruction |
|---:|---|
| 529 | At one certified conjugate \(z\), every \(\Phi_n(z)\) has positive real part. |
| 14 | The possible values of \(\log\Phi_n(z)-\log\Phi_m(z)\) miss every odd multiple of \(\pi i\), so the two values cannot be opposites. |
| 7 | For the five remaining representatives under \(x\mapsto -x\), the respective maximum totient gaps were \(40,322,78,172,64\). No signed gap satisfied both the totient divisibility constraints and the log bounds at the other conjugates. |

These exclusions used integer Rouché tests to certify root disks. The log bounds retained Möbius-product terms through exponent \(384\), with an explicit tail bound \(\sum_{j>384}j r^j\) at certified radius \(r<1\). Primes beyond the truncation were therefore covered, not assumed absent.

For **\(n=2\)**, the catalogue also certified a minimum largest-root modulus of \(107/100\), forcing \(\varphi(m)-1\le349\). Exactly 672 indices \(m\ge3\) met that bound, the largest being \(1470\). Of 363,550 degree-eligible polynomial–index tests, only two survived evaluation at \(-1,1,2,-2,3\); **both had nonzero exact polynomial remainder**.

On the requested \(3\le n<m\le100000\) grid, the modular sieve covered **97,184,695 pairs** with gaps \(2\) through \(664\). Its sole first-prime collision was \(F=x^6-x^5-x^4+x^2+1\) at \((64515,65674)\), gap \(20\). At the root \(958664066\) of \(F\bmod 1000000097\), the cyclotomic sum was \(890821666\ne0\). Together with the prior quartic exclusion, this means any unequal-degree counterexample on that grid needs a non-cyclotomic unit factor of degree **at least eight**.
