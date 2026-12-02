REPORT:

No counterexample occurs in the two-gain deletion census. All 320 retained-point masks give dual Chow polynomials with **five simple negative zeros**. This rules out the proposed family over \(\mathbb F_2\) and \(\mathbb F_3\), not Conjecture 7.3 in general.

| Field | Masks | Distinct \((A,B,C)\) | Minimum \(B^2-4AC\) | Maximum \(4G(-1/2)\) |
|---|---:|---:|---:|---:|
| \(\mathbb F_2\) | 64 | 23 | 12,277,104 | −1,335 |
| \(\mathbb F_3\) | 256 | 82 | 262,873,753 | −7,159 |

**Exact certificate.** For each mask, I deduplicated the ambient subspace traces on the retained points, ranked them by span, and computed \(H^*=(B^{-1}Z)_{\hat0\hat1}\) using the interval entries \(B_d=(-1)^d(1+x+\cdots+x^d)\) and \(Z_d=(-x)^d\). Every resulting gamma quadratic \(G(t)=A+Bt+Ct^2\) has \(A,C>0\). The last column certifies a common separator: each \(G\) has one root below \(-1/2\) and one in \((-1/2,0)\). Each lifts to two distinct negative reciprocal roots of \(H^*(x)=(1+x)^5G(x/(1+x)^2)\); the fifth root is \(-1\).

The collision ratio \(4AC/B^2\) stayed below \(1/3\), versus \(1\) for a repeated root. Its binary maximum was \(1235256/3916441\) at the full mask `0x3f`, with \((A,B,C)=(1056,15832,18716)\). Its ternary maximum occurred **before** full retention: \(1442229120/4880000449\) at `0xdd`, with \((A,B,C)=(4464,69857,80770)\). Equivalently, that mask retains every direction on both gain planes except \(u=(1,1)\). Both maximizing triples were independently checked by the flag-\(h\) formula.
