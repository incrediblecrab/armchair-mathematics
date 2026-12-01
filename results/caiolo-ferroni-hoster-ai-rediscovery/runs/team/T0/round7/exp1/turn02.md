REPORT:

**No counterexample: H1 is excluded for every integer \(s\ge4\).** The non-Pappus family and all three Pappus controls have six distinct negative dual Chow zeros. In fact, the same cuts separate the three gamma roots in every case: one lies in each of \((-\infty,-1)\), \((-1,-1/8)\), and \((-1/8,0)\).

The exact polynomials are \(H^*(x)=(1+x)^6G(x/(1+x)^2)\). With \(u=s-4\), the coefficient vector of \(G\), in ascending powers, is \(A+uB+\binom{u}{2}C\):

| Copies with `789` restored, by port | \(A\) | \(B\) | \(C\) |
|---|---|---|---|
| Neither | (1160, 62000, 246425, 65162) | (1180, 60397, 232516, 59875) | (400, 19736, 74296, 18803) |
| 7 only | (1108, 58729, 232549, 61312) | (1124, 57113, 219015, 56216) | (380, 18640, 69902, 17634) |
| 1 only | (1100, 57860, 227846, 59812) | (1120, 56316, 214582, 54817) | (380, 18391, 68481, 17189) |
| Both | (1051, 54818, 215059, 56294) | (1067, 53257, 202138, 51476) | (361, 17369, 64431, 16122) |

I counted flat flags after deduplicating deletion traces and applied Theorem 4.9. Interpolation used \(s=4,5,6\); direct enumeration at \(s=7\) agreed in all four cases. The quadratic bound holds because the nested proper uniform sections of a flag use at most two private labels before the first full section.

**Exact root certificate.** Each cubic represented by a table entry has positive leading coefficient and signs \(+,-,+\) at \(-1,-1/8,0\). The nonnegative Newton weights preserve those signs. Each of the resulting three negative roots \(t\) gives two distinct negative reciprocal roots of \(t(1+x)^2=x\). Exact real-root isolation also returned **no real roots** for any of the four degree-eight discriminants \(\operatorname{disc}_t G(s,t)\).

Restoring `789` at port 1 lowers every gamma coefficient more than restoring it at port 7, even though only the latter adds a port-spanning pair. The flags detect the asymmetry, but it never destroys the common root separation. This supports Conjecture 7.3 for these families, not a proof in general.
