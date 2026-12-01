REPORT:

**H3 is excluded for all proposed gain sizes \(q_1,q_2,q_3\ge2\).** Every rank-ten complete lift matroid in this family has nine simple negative dual Chow zeros. This supports Conjecture 7.3 without settling it for other matroids.

I counted all 512 rank-selected flags symbolically, splitting each flag at its last flat not containing \(u\). The gain factor telescopes up to that flat and is absent thereafter. Subset Möbius inversion and Theorem 4.9 then give the quartic \(G(t)\) exactly, with parameter multidegree at most \((2,3,4)\). For example, at the unequal densities \((2,4,16)\), its coefficients in ascending order are
\[
(4831838208,\ 895206932736,\ 14720494883748,\ 42727222590567,\ 19031508848313).
\]

**Exact family certificate.** In the ordinary monomial basis in \(q_1-2,q_2-2,q_3-2\), all 60 coefficients of each expression below are strictly positive:

| Signed expression | Smallest coefficient | Constant term |
|---|---:|---:|
| \(G(0)\) | 288 | 147456 |
| \(-64^4G(-1/64)\) | 5693902644 | 3113625454075 |
| \(8^4G(-1/8)\) | 10473628 | 6534649965 |
| \(-G(-1)\) | 572232 | 351205858 |
| \([t^4]G(t)\) | 1075788 | 769402053 |

Thus \(G(-y)\) has a root in each of \((0,1/64),(1/64,1/8),(1/8,1),(1,\infty)\) throughout the entire parameter range. Its degree is four, so each root is simple. In \(H^*(x)=(1+x)^9G(x/(1+x)^2)\), each negative gamma root gives two distinct negative reciprocal zeros; the ninth zero is \(-1\).

On the original 27-point grid, every gamma polynomial was square-free with Sturm variations \((4,0,0)\) at \((-\infty,0,+\infty)\). Increasing one density moved **all four** gamma roots farther from zero in all 54 adjacent grid comparisons, but none crossed a common cut.
