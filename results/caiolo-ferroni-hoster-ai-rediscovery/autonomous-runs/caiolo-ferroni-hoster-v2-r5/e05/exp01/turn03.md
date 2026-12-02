REPORT:

**The crossing-split family gives no counterexample for \(n=8\) or \(9\).** Every matroid in the proposed family has only simple, strictly negative dual Chow zeros: five for \(n=8\), six for \(n=9\). This excludes the entire family at those sizes, not Conjecture 7.3 in general.

Let \(m_a\) count selected splits with smaller shore of size \(a\). Theorem 4.9 gives \(G=G_0+\sum_a m_a\Delta_a\), with these exact coefficients in ascending degree:

| | \(n=8\) | \(n=9\) |
|---|---:|---:|
| \(G_0\) | \((8028,131513,164532)\) | \((69264,2131350,6091614,1249920)\) |
| \(\Delta_1\) | \((-720,-11498,-14424)\) | \((-5040,-147518,-416724,-85680)\) |
| \(\Delta_2\) | \((-120,-2554,-3837)\) | \((-720,-27640,-92145,-21420)\) |
| \(\Delta_3\) | \((-48,-1136,-1851)\) | \((-240,-10250,-36975,-9180)\) |
| \(\Delta_4\) | \((-36,-877,-1464)\) | \((-144,-6408,-23913,-6120)\) |

Only flags containing the coatom rank change. If the preceding partition has \(i,j\) blocks on the two shores, the new coatom gives one continuation in place of \(S(i,2)+S(j,2)\) old ones, where \(S\) is a Stirling number of the second kind. Crossing prevents double subtraction. Independently, incidence-kernel inversion on partition flats reproduced \(G_0\) and all four single-split polynomials for each \(n\), at \(r\) distinct integer evaluations each—enough to determine \(H^*\) of degree \(r-1\).

The exact discriminant screen covered **8,437** count vectors for \(n=8\) and **32,510** for \(n=9\), before requiring realizability. The minimum discriminants were respectively \(1{,}311{,}358{,}185\) and \(176{,}018{,}367{,}529{,}473{,}110{,}451{,}216\), both at the formal vector assigning the entire Milner bound to size-two shores.

**A shorter root certificate** covers even fractional counts. Apart from the lone singleton split, all counts lie in \(m_2+m_3+m_4\le L\), with \(L=35,56\) respectively. Since evaluation is affine, checking the simplex vertices and the singleton gives:

| \(n\) | Minimum leading coefficient | Minimum \(G(0)\) | Minimum \(G(-1)\) | Maximum \(4^{\deg G}G(-1/4)\) |
|---|---:|---:|---:|---:|
| 8 | 30,237 | 3,828 | — | −77,007 |
| 9 | 50,400 | 28,944 | 326,528 | −3,808,168 |

Thus the quadratic changes sign across each interval cut out by \(-\infty,-1/4,0\); the cubic does so across those cut out by \(-\infty,-1,-1/4,0\). These intervals exhaust the degree. Each negative root \(t\) lifts to two distinct negative reciprocal roots of \(H^*\) via \(tx^2+(2t-1)x+t=0\); the sole remaining root is \(-1\) for \(n=8\).
