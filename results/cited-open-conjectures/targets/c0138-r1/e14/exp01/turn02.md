REPORT:
**The hypothesis holds.** No degree-9 witness has \(2\le q\le4096\) and \(D\ge2q\). Combined with the prior exclusion for \(D<2q\), this rules out a witness to the specified minimum-numerator test throughout that denominator range, with no height bound.

A witness in the tested range must satisfy \(q<p\), \(4p^{12}<q^{21}\), and \(2q\le D<q^4\). I enumerated all **1,686,816,288** coprime \((p,q)\) satisfying the numerator and denominator bounds. For each modulus, the exact count whose absolute least residue of \(p^9\) lay in \([2q,q^4)\) was:

| Modulus | \(q^5\) | \(q^6\) | \(q^7\) | \(q^8\) | \(q^9\) |
|---|---:|---:|---:|---:|---:|
| Survivors | 1,294,022 | 669 | 2 | 0 | 0 |

Since \(p^9-kq^9\equiv p^9\pmod{q^8}\) and \(D<q^4\le q^8/2\), any witness would have survived modulo \(q^8\). None did. This closes the search window, not the global conjecture.
