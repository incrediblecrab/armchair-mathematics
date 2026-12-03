REPORT:

No counterexample. The predicted collision-free prefix occurred in all three explicit examples, and each prime had a certified nonresidue surviving **every** row through \(m=(p-1)/2\).

| \(\ell\) | \(p\) | All nonresidue hits through \(2n\), by row | \((T,E,H_{2n})\) | \(H_m\) | Surviving \(c\) | \(\prod_{r=0}^{m}Q_r(c)\bmod p\) |
|---:|---:|---|---|---:|---:|---:|
| 3 | 5 | \(2:\{2\}\) | \((1,0,1)\) | 1 | 3 | 4 |
| 5 | 47 | \(3:\{10\}\) | \((1,0,22)\) | 12 | 5 | 33 |
| 7 | 239 | \(4:\{139\};\ 6:\{56,78,215\}\) | \((4,0,115)\) | 65 | 7 | 146 |

In each row of the table, \(c^m\equiv-1\pmod p\). The counts and products are reproducible from \(q_0=q_1=1\) and
\[
(r+1)q_{r+1}=(2r+1)c^{\,r\bmod 2}q_r-rq_{r-1}\pmod p.
\]
The local computation also verified \(P_{n+j}\equiv P_{n-j}\pmod\ell\), squarefreeness of the reduced lower row, and leading-coefficient valuation one for all 517 pairs \((\ell,j)\) with odd prime \(\ell\le97\) and \(1\le j\le n\).

**The prescribed prefix cannot by itself cover all nonresidues, even at an exceptional small prime.** To see this, let \(s_r\) be the product of the roots of \(Q_r\), with empty product one. The Legendre coefficients give
\[
\frac{s_r}{s_{r-1}}=\frac{1}{2r-1}
\begin{cases}1&r\text{ even},\\r^2&r\text{ odd}.\end{cases}
\]
Since \(\sqrt{s_r}\) is a product of roots of \(P_r\), the joint splitting field contains \(\sqrt{2r-1}\). For \(1\le r\le2n\), inertia at \(\ell\) fixes each such square root except \(\sqrt{\ell}\), which its generator negates. The odd power \(A\) preserves these signs. Thus at a prime with the specified Frobenius, every odd integer through \(4n-1\) is a square modulo \(p\) **except** \(\ell\).

Now put \(k=\lceil n/2\rceil\). Full prefix coverage would require \(m=T=k^2\), so \(p=2k^2+1\). For \(k\ge2\),
\[
(4k-1)(4k+1)\equiv 3(2k-1)(2k+1)\pmod p
\]
because the two sides differ by \(2p\). Yet exactly one factor on the left is \(\ell\), and every factor on the right is an odd square modulo \(p\) below \(\ell\). Their quadratic characters are opposite, a contradiction. For \(k=1\), the required \(p=3\) violates \(p>4n\).

The hypothesis therefore produces quadratically many distinct hits in \(n\), as intended, but always leaves a prefix survivor. Later rows remain uncontrolled in general; the full computations support Conjecture 1.7 at the three displayed primes, not a universal proof.
