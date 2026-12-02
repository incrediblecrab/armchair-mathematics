REPORT:

**No counterexample.** All three dualized Pappus 2-sums have ten distinct, strictly negative zeros. The related rank-9 petal construction also has only strictly negative zeros, for either toggle and every triple of prime-power orders \(q_i\ge2\). This rules out the proposed family, not a counterexample elsewhere.

**Rank 11.** A toggle is 1 when line \(789\) is present. The table gives the coefficients of \(H^*(x)\) through its middle term; the remaining five are determined by \(h_{10-i}=h_i\). Sturm variations were computed on each individual \(H^*\).

| Toggles | Hyperplanes | \((h_0,h_1,h_2,h_3,h_4,h_5)\) | \(V(-\infty),V(0)\) |
|---|---:|---|---|
| 00 | 1692 | (1463, 1888017, 107352547, 1310481193, 5282616623, 8282424639) | (10, 0) |
| 01 | 1492 | (1415, 1801450, 101872209, 1240100595, 4991816915, 7823052991) | (10, 0) |
| 11 | 1317 | (1368, 1718246, 96650632, 1173358547, 4716730826, 7388841300) | (10, 0) |

The hyperplane checksum is \(1317-2(1492)+1692=25\). Independently, each twin has 46 circuits avoiding port 9. Adding \(789\) creates one port circuit and removes six four-element port circuits, lowering the port-circuit count from 40 to 35. Thus the dual hyperplane counts are \(2\cdot46+c_ac_b\), with \(c_0=40,c_1=35\).

For the polynomial computation, I filtered all \(2^{16}\) subsets by single-element rank increases in the **dual matroid**. On the resulting flats I solved \(AP=Z(-x)_{\cdot,E}\), where for \(F\subseteq G\) of rank gap \(d\), \(A_{FG}=(-1)^d(1+x+\cdots+x^d)\) and \(Z(-x)_{FG}=(-x)^d\). By Propositions 4.6–4.7, \(P_{\varnothing}=H^*\). Adding \(789\) on either side lowers every coefficient but does not change the root count.

**Rank-9 petals.** The three port-spanning pairs had joint rank 6 without \(789\) and 5 with it. All 54 individual tests with \(q_i\in\{2,3,4\}\) gave Sturm variations \((8,0)\).

The all-orders certificate uses \(H^*(x)=(1+x)^8G(x/(1+x)^2)\). Each coefficient of \(G\) has degree at most three in each \(q_i\): a local flat chain chooses at most a point and then a containing line, with at most \(q_i(q_i+1)\) point choices and \(q_i\) nonport-line choices through it. Exact differences on \(\{2,3,4,5\}^3\) therefore recover the expansion in \(\prod_i\binom{q_i-2}{a_i}\), \(0\le a_i\le3\).

Across all 128 coefficient quartics \(C\) for the two toggles, the componentwise minima of
\[
\bigl(C(0),\;-32^4C(-1/32),\;4^4C(-1/4),\;-C(-1),\;[t^4]C(t)\bigr)
\]
were \((4104,\ 3520007280,\ 8093520,\ 589680,\ 343440)\). All five are positive. The binomial weights are nonnegative and the order-zero weight is one, so \(G(-z)\) alternates signs at \(0,1/32,1/4,1,+\infty\). This forces four distinct negative gamma roots; each gives two distinct negative reciprocal roots of \(H^*\).
