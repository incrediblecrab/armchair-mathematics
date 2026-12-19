REPORT:

**No counterexample in all 336 eligible pairs.** Every trace sum \(H=R_n+R_m\) had exactly one non-cyclotomic irreducible factor, with multiplicity one. In every case that factor also remained irreducible after lifting. Thus Nicol’s conjecture holds for every pair in the specified search, not just at the trace level.

| Common totient | Coprime pairs tested | Pairs with any cyclotomic factor |
|---:|---:|---:|
| 144 | 2 | 0 |
| 192 | 20 | 3 |
| 240 | 67 | 7 |
| 288 | 54 | 6 |
| 360 | 87 | 4 |
| 480 | 106 | 10 |
| **Total** | **336** | **30** |

**Seed certificate, \((241,1050)\).** The primitive degree-120 polynomial \(H=R_{241}+R_{1050}\) has leading coefficient \(2\). Its irreducible factor degrees modulo \(3,5,7\), respectively, were
\[
(4,4,16,96),\qquad (4,38,78),\qquad (18,43,59).
\]
A rational factor’s degree must be a subset sum in every row, since none of these primes divides the leading coefficient. The only common subset sums are \(0\) and \(120\), so \(H\) is irreducible over \(\mathbb Q\). Exact evaluation gave \(H(-2)=2\) and \(8^{120}H(-15/8)<0\). Hence \(H\) has a real root \(\alpha\in(-2,-15/8)\). Since \(\alpha^2-4<0\), it cannot be a square in the real field \(\mathbb Q(\alpha)\). A root of \(X^2-\alpha X+1\) therefore has degree \(240\) over \(\mathbb Q\). This proves that **\(\Phi_{241}+\Phi_{1050}\) itself is irreducible**.

For the full search, cyclotomic trace factors were identified by exact equality with \(R_j\), retaining multiplicities. The index check was exhaustive: \(\varphi(j)\le480\) permits at most five distinct prime divisors, so \(j/\varphi(j)\le77/16\) and \(j\le2310\). For each surviving irreducible factor, exact evaluation at the grid \(t/8\) certified a root in \((-2,2)\), giving the same lift argument as for the seed. The two-factor hypothesis is ruled out in these buckets; this finite result does not settle the conjecture outside them.
