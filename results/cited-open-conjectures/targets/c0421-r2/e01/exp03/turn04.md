REPORT:

**No counterexample was found.** I tested every nonresidue and every row \(0\le r\le n=(p-1)/2\) for all 157 primes \(p\le10{,}000\) in the \(t\ge2\) family. The smallest surviving fraction was \(5/14\), at \(p=29\). For all 25 primes \(p\le50{,}000\) in the stronger \(t\ge5\) family, **more than half** the nonresidues survived.

| \(p\) | Forced prefix \(t\) | Distinct prefix hits / degree budget \(\lfloor t^2/4\rfloor\) | Full-range survivors / \(n\) |
|---:|---:|---:|---:|
| 29 | 3 | 2/2 | 5/14 |
| 9029 | 5 | 6/6 | 2613/4514 |
| 30029 | 8 | 2/16 | 8810/15014 |

The sign condition worked as predicted: \(M_t=0\). But it does not force splitting. For example, \(16Q_6(Y)=231Y^3-315Y^2+105Y-5\) has discriminant \(2\cdot5040^2\), a nonzero nonsquare at every prime in the \(t\ge6\) family. Thus this cubic has exactly one field root and can hit **at most one** nonresidue, not three. At \(t=24\), the two family primes below \(2^{64}\) hit only 16 and 19 distinct nonresidues, respectively, out of a degree budget of 144. Those are prefix counts, not full-range tests.

A larger **full-range certificate** is \(t=11,\ p=29{,}099{,}069,\ n=14{,}549{,}534,\ c=3\). Exact modular evaluation gives
\[
3^n\equiv-1,\qquad \prod_{r=0}^{n}Q_r(3)\equiv2{,}284{,}109\pmod p.
\]
To reproduce it, start with \(q_0=q_1=1\) and iterate \((r+1)q_{r+1}=(2r+1)3^{r\bmod2}q_r-rq_{r-1}\) modulo \(p\), multiplying the resulting \(q_r\).

**Verdict:** forcing the root-product signs looks unpromising as a route to a counterexample. Even a prefix attaining its entire degree budget, as at \(p=9029\), left a majority of nonresidues untouched after the final row. The evidence favors Conjecture 1.7 but does not prove it.
