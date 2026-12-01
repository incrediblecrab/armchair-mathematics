REPORT:

**No counterexample.** All **1,638** realizable slope-multiplicity profiles for \(k=5,6,7,8\) give dual Chow polynomials with distinct, strictly negative zeros. This rules out H3 at ranks \(7\) through \(10\) for every slope assignment, not just the matrices sampled for independent checks.

I counted flags by whether \(\operatorname{span}(F)\cap W\) passes through a line. If it does, the first flat at that line must contain a pair generating it. The resulting flag counts depend only on the line’s multiplicity \(h\). Flag-\(h\) inversion and Theorem 4.9 then give \(G=B_0+\sum_h n_h B_h\), where \(B_0\) is the no-line contribution and \(n_h\) counts slopes of multiplicity \(h\).

**Exact root certificate.** Set \(U_h=hB_0+3kB_h\), so \(3kG=\sum_h n_hU_h\). Every \(U_h\) has positive constant and leading coefficients. At each separator \(t=-a/b\) below, the table gives the minimum over \(1\le h\le k\) of \(b^{\deg G}U_h(t)\) after applying the indicated sign.

| \(k\) | Profiles | Separators, from zero toward \(-\infty\) | Signed minima, in order |
|---:|---:|---|---|
| 5 | 84 | \(-1/9,-2/7\) | \((-,+):\ 2022386,\ 728695\) |
| 6 | 199 | \(-1/9,-2/7\) | \((-,+):\ 2387215,\ 40531256\) |
| 7 | 436 | \(-1/25,-1/12,-6/13\) | \((-,+,-):\ 17726366336,\ 142790347,\ 291271421\) |
| 8 | 919 | \(-1/25,-1/12,-6/13\) | \((-,+,-):\ 9968470449,\ 22852788040,\ 1855359126328\) |

Thus the signs alternate from \(0\) to \(-\infty\), isolating all three cubic or all four quartic roots. The certificate holds even for **nonnegative real** profile counts satisfying \(\sum_h h n_h=3k\). Each negative gamma root lifts to two distinct negative reciprocal zeros of \(H^*\); the only additional zero is a simple \(-1\) when \(k+1\) is odd.

**Concentration helped, but not monotonically.** At every tested rank, the normalized discriminant \(\operatorname{disc}(G)/(\gamma_0\gamma_{\deg G})^{\deg G-1}\) was smallest at \((k,k,k)\) and largest when every slope was distinct. At \(k=6\), concentrating one incidence lowered it in 774 profile transitions and raised it in 172. For the minimum, take all six rows to have slopes \((0,1,2)\). Independent subset-rank enumeration found 6,154 flats; Theorem 4.1 gave
\[
H^*(x)=1267(1+x^7)+126174(x+x^6)+1496471(x^2+x^5)+4638392(x^3+x^4).
\]
Its gamma vector is \((1267,117305,883339,770980)\). Concentration changes the polynomial substantially, but it never breaks the common root separation in the tested family.
