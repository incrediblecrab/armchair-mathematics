REPORT:

**No counterexample.** All 58 parameter orbits in the prescribed search passed. More strongly, for \(k=2,3\) and every prescribed pair assignment \(n\), the dual Chow polynomial has \(4k-1\) **distinct negative zeros for arbitrary nonnegative integer surpluses on all four blocks**. Thus concentrating versus distributing the pair ranks cannot break real-rootedness in this family at either \(k\).

| \(k\) | Orbits with 0, 1, 2 enlarged blocks | Distinct \(H^*\) | \(\deg P\) | Sturm variations \(V(-\infty),V(0),V(+\infty)\) in every case |
|---|---:|---:|---:|---:|
| 2 | 3, 6, 9 | 14 | 3 | \(3,0,0\) |
| 3 | 6, 14, 20 | 27 | 5 | \(5,0,0\) |

Here \(P=G/\gcd(G,G')\). The following are exact full polynomials for contrasting assignments, with \(s=(2,2,0,0)\) and pair order \(12,13,14,23,24,34\). Each row gives \(G(t)=\sum_i g_it^i\) and **\(H^*(x)=\sum_i g_i x^i(1+x)^{4k-1-2i}\)**.

| \(k\) | \(n\) | \((g_0,\ldots,g_d)\) |
|---|---|---|
| 2 | \((2,0,0,0,0,0)\) | \((44441,6363266,57391607,55985221)\) |
| 2 | \((1,1,0,0,0,0)\) | \((44841,6433950,58101373,56727475)\) |
| 3 | \((3,0,0,0,0,0)\) | \((12591432,31809663665,2489733826016,30275873309191,76781998549652,32211429407161)\) |
| 3 | \((1,1,1,0,0,0)\) | \((12669979,32047575488,2510109173176,30538463163312,77477086093847,32513132717998)\) |

**Common-cut certificate.** I retained profiles by testing every available single-element addition and applied Propositions 4.6–4.7 with binomial subflat multiplicities. To make the surplus test exact for unbounded \(s\), put \(c=2k\). A flat either contains an entire block or contains fewer than \(c\) of its elements. When a chain first completes block \(i\) from \(p_i<c\) elements, its multiplicity contributes \(\binom{c+s_i}{p_i}\); subsequent steps contribute no further dependence on \(s_i\). Vandermonde expansion therefore gives the finite identity
\[
G_{n,s}(t)=\sum_{\alpha\in\{0,\ldots,c-1\}^4}
Q_{n,\alpha}(t)\prod_{i=1}^4\binom{s_i}{\alpha_i}.
\]

The table gives the common cuts \(t=-q_j\), ordered away from zero. For \(q_j=a_j/b_j\), each margin is the exact minimum of \((-1)^j b_j^d Q_{n,\alpha}(-q_j)\) over **all nonzero rows**, with \(j\) starting at 1.

| \(k\) | Nonzero rows / total | Common \(q_j\) | Minimum signed margins |
|---|---:|---|---|
| 2 | 531 / 768 | \(1/25,\ 1/3\) | \(35531,\ 1011\) |
| 3 | 4803 / 7776 | \(1/250,\ 1/25,\ 1/6,\ 1\) | \(4806921111498,\ 545281902,\ 8604806,\ 882894\) |

Every nonzero row had positive constant and degree-\(d\) coefficients, and \(Q_{n,0}\) was always nonzero. The binomial weights are nonnegative, so \(G_{n,s}\) inherits all strict signs. Together with the signs at zero and \(-\infty\), the cuts isolate \(d\) distinct negative roots. Each lifts to two negative reciprocal roots of \(H^*\), with \(-1\) the remaining simple root. This rules out H2 at \(k=2,3\) and supports, but does not settle, Conjecture 7.3.
