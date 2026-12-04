REPORT:

No counterexample. Across all 48 transitions, the exact meet-in-the-middle search found **zero masks with \(M_0=0\)**. This covers 51,539,607,552 mask assignments, counting overlaps between windows. By Lemma 3.1, every tested profile has degree exactly \(n\), hence deficit **zero**. None reached the squared-moment test.

The table gives the computed thresholds \(b\) and an independent modular certificate. For each period \(P\), the listed residue holds for **every** mask at all three starts \(b-22,b-15,b-8\).

| \(n\) | Prime \(p\) | \(b\), \(P=7\) | \(b\), \(P=11\) | \(M_0\bmod p\), \(P=7\) | \(M_0\bmod p\), \(P=11\) |
|---:|---:|---:|---:|---:|---:|
| 8266 | 4133 | 3212 | 3551 | 4131 | 4131 |
| 8276 | 4133 | 3216 | 3556 | 504 | 504 |
| 8278 | 4139 | 3217 | 3557 | 4137 | 4137 |
| 8280 | 4139 | 3218 | 3557 | 4 | 4 |
| 8282 | 4139 | 3218 | 3558 | 4127 | 4127 |
| 8284 | 4139 | 3219 | 3559 | 40 | 40 |
| 8300 | 4139 | 3225 | 3566 | 3317 | 3600 |
| 8302 | 4139 | 3226 | 3567 | 1678 | 1457 |

To reproduce the certificate, write \(n=2p+h\). Since \((1-x)^n\equiv(1-x^p)^2(1-x)^h\pmod p\), the only layers that can contribute to \(M_0\bmod p\) lie in \([0,h]\), \([p,p+h]\), and \([2p,2p+h]\). The two outer intervals are in the zero tails; the middle interval is in the fixed periodic core. Thus, independently of the transition bits,
\[
M_0(F)\equiv -2\!\!\sum_{\substack{0\le j\le h\\j\equiv h/2\pmod P}}(-1)^j\binom hj\pmod p.
\]
Every residue is nonzero. The proposed repair therefore fails for an arithmetic reason, not for lack of enough masks: **even arbitrary changes outside those three intervals cannot cancel the mass**. This rules out the tested family, not the conjecture.
