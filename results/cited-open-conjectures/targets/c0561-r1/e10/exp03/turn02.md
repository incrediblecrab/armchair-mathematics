REPORT:

**No counterexample occurs in this two-quota family.** Across all 18 choices of \((L,a,\Delta)\), exactly 935 of the 16,368 positive quotas with nonempty frontiers exceeded \(\binom{19}{8}=75{,}582\). Every one of those 935 frontiers shattered an explicit 9-set.

**Shattering certificate.** Using coordinates \(0,\ldots,18\), the same set \(S=\{0,1,3,5,7,12,14,16,18\}\) certifies 932 cases. For the other three, all with \(a=18,\Delta=0\), use \(S=\{10,\ldots,18\}\) at \((L,q)=(32,260),(48,388)\), and \(S=\{0,\ldots,8\}\) at \((64,516)\).

The table lists **all** over-bound quotas, with inclusive endpoints. Every unlisted positive quota meets the size bound.

| \(L\) | \(a\) | \(\Delta=-8\) | \(\Delta=0\) | \(\Delta=8\) |
|---:|---:|---|---|---|
| 32 | 7 | none | 271 | none |
| 32 | 18 | 264–277, 297–308 | 260–273, 293–305 | 256–269, 289–300 |
| 48 | 7 | 397–422, 444–469 | 393–418, 441–466 | 389–414, 436–461 |
| 48 | 18 | 392–421, 441–468 | 388–417, 437–465 | 384–413, 433–460 |
| 64 | 7 | 525–566, 588–629 | 521–562, 585–626 | 516–558, 580–621 |
| 64 | 18 | 520–565, 585–628 | 516–561, 581–625 | 512–557, 577–620 |

To verify the certificate, put \(g(A)=\min(w(A),v(A)-\Delta)\). For each nonempty mask \(A\), count it at exactly the integers \(q\) satisfying
\[
\max_{i\in A}g(A\setminus\{i\})<q\le g(A).
\]
Positive weights make this exactly the inclusion-minimality test. For each listed quota and its assigned \(S\), I counted these masks separately for every trace \(T=A\cap S\). The minimum over all \(935\cdot512\) trace counts was **1**: not a single required trace was absent.

At \(L=64,a=18\), every offset attained the full Sperner maximum \(92{,}378\). Size was not the obstacle: every frontier large enough to violate the conjecture had VC-dimension at least 9. This rules out the specified parameter family, not the general conjecture.
