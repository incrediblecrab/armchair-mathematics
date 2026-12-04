REPORT:
No counterexample was found. The exact search excludes every catalogue-derived witness of conductor at most \(500{,}000\) whose recovered triple has \(c\le 10^{36}\). **Catalogue coverage is height-limited:** the ecdata files were unavailable offline, so no catalogue rows were read and no catalogue-wide height bound was verified.

Instead, I searched a superset. Every odd prime dividing a primitive gap triple’s \(abc\) has negative valuation in the curve’s \(j\)-invariant and therefore divides its conductor. Thus conductor \(\le 500{,}000\) implies \(N=\operatorname{rad}(abc)\le 10^6\). A witness must have its defect as the smallest term and satisfy \(b^2>N^3\).

Through \(c\le10^{18}\), exactly two primitive triples with \(N\le10^6\) passed \(b^2>N^3\) and had an \(s\)-th power among \(b,c\) for some \(s\ge4\). Testing both orientations and every admissible degree gave these maximal-\(q\) presentations:

| Triple \((a,b,c)\) | \(s\) | \(p/q\) | \(k\) | \(P\) |
|---|---:|---:|---:|---:|
| \((2,6436341,6436343)\) | 5 | \(23/9\) | 109 | 45,126 |
| \((343,59049,59392)\) | 5 | \(9/4\) | 58 | 716,184 |
| \((343,59049,59392)\) | 10 | \(3/2\) | 58 | 119,364 |

Through \(c\le10^{36}\), I tested the lower threshold \(R=b^2/P^3\ge1/3\) among radical-filtered presentations. The search enumerated 3,978,028 values with \(\operatorname{rad}(U)\le500\), where \(U=kq^s\). In the complement, \(\operatorname{rad}(p)\operatorname{rad}(a)\le\lfloor10^6/501\rfloor=1996\); that search tested 85,215,961 orientations, including overlap to recover the control independently. **Only \(23^5-109\cdot9^5=2\) reached \(R\ge1/3\).** Its exact certificate is
\[
N^3=3{,}403{,}429{,}454{,}088
< b^2=41{,}426{,}485{,}468{,}281
< P^3=91{,}892{,}595{,}260{,}376,
\qquad R=\frac{4{,}782{,}969}{10{,}609{,}624}.
\]

The catalogue hypothesis therefore looks unpromising, but is not fully exhausted. One check would close the remaining height gap: verify \(4c_4<3(10^{36}+1)^2\) on every full-rational-2-torsion catalogue model. Indeed, if \(g\) is the gcd of the adjacent gaps in the integral \(4x\)-coordinates, then \(4c_4=g^2(3c^2+(a-b)^2)\ge3c^2\). The finite evidence favors the bound; it does not prove the conjecture globally.
