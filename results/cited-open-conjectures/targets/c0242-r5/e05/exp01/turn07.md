REPORT:

**The hypothesis holds at \(n=8201\): the zero vector is the only ternary asymmetry vector satisfying both even centered moment equations.** No counterexample exists at 8201 or 8202, taking the reported bound at 8200 as given. This supports the conjecture but does not settle it for every \(n\).

**Exact exclusion.** Set \(a_k=F(k)-F(8201-k)\), \(B_k=(-1)^k\binom{8201}{k}\), and \(C_k=B_k(8201-2k)^2\) for \(0\le k\le4100\). The equations tested were \(\sum B_ka_k=\sum C_ka_k=0\). The sparse coefficient rows were checked against these integer coefficients at every index. The mod-911 and mod-1171 filters forced \(a_0,\ldots,a_4=0\); of the \(3^6=729\) assignments to \(a_5,\ldots,a_{10}\), only zero passed both mod-8191 equations. The mod-4099 equations then forced \(a_{4099}=a_{4100}=0\).

For each remaining possible first nonzero index \(t=11,\ldots,4098\), normalize \(a_t=1\) by negating the vector if necessary. To reproduce the exclusion, take primes \(4100<p\le8201-t\) in descending order. At each prime extend every surviving prefix through \(k=8201-p\) by all ternary assignments, retaining exactly those satisfying both congruences modulo \(p\). Lucas’s theorem makes every later half-row coefficient zero modulo \(p\), so an empty join excludes every completion. Use the full remaining row modulo 8209 as the final test if needed.

| First empty join | 1 | 2 | 3 | 4 | 5 |
|---|---:|---:|---:|---:|---:|
| Number of first indices \(t\) | 3724 | 258 | 86 | 19 | 1 |

All **4088** indices were excluded. The sole five-join branch was \(t=2563\): at primes \(5623,5591,5581,5573,5569\), its exact surviving-prefix counts were \(1,\ 59{,}279{,}204,\ 111{,}755,\ 21,\ 0\). A full replay reproduced the exclusions. SHA-256 of one byte per \(t=0,\ldots,4100\), zero for a seed and otherwise the first-empty-join number: `08b9eded247b4dda9a6b582a01264251582e362077a9c61c32cffd03f8b80d02`.

**Why this settles both sizes.** At 8201, a deficit-four candidate would have degree at most 8197. Rigidity gives \(F(k)=F(8201-k)\), so by interpolation its polynomial is even about \(8201/2\) and has degree at most **8196**. Dropping the last weight preserves nonconstancy because it duplicates the first value. That would give deficit at least four at 8200, contrary to the reported bound.

At 8202, a candidate would have degree at most 8198. Both restrictions \(F(k)\) and \(F(k+1)\) on \(0,\ldots,8201\) therefore have vanishing centered moments of orders zero and two. Applying rigidity to each restriction and composing their reflections gives \(F(k)=F(k+2)\). The only nonconstant Boolean possibilities are the two parity profiles, whose zeroth moments are \(\pm2^{8201}\), not zero.
