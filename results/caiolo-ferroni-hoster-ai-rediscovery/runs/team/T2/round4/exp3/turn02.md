REPORT:

**No counterexample occurs in H3.** All 32 cases—16 switching classes on \(C_3\square P_3\), each with frame and lift rank—have eight distinct negative dual Chow zeros. The same three rational numbers separate the four gamma roots in every case. This exhausts the proposed family and supports, but does not prove, Conjecture 7.3.

The table gives the exact dual Chow polynomials as \(H^*(x)=\sum_{i=0}^4 g_i x^i(1+x)^{8-2i}\), with vectors in ascending order. Switch so the middle triangle is all negative and all vertical edges are positive. Each outer triangle then has either all edges negative or a single negative edge; “same” and “different” compare the column pairs of those single edges.

| Outer triangles | Switching classes | Frame \((g_0,\ldots,g_4)\) | Lift \((g_0,\ldots,g_4)\) |
|---|---:|---|---|
| All / all | 1 | (598, 144337, 2243367, 4850043, 867448) | (529, 121854, 1849434, 3942200, 699145) |
| All / single | 6 | (688, 167913, 2594636, 5567894, 988140) | (610, 142189, 2142879, 4526822, 795113) |
| Singles, same | 3 | (771, 189756, 2919429, 6231549, 1100048) | (684, 160791, 2409848, 5057248, 882297) |
| Singles, different | 6 | (779, 191158, 2936373, 6259631, 1103934) | (692, 162193, 2426792, 5085330, 886183) |

**Exact root certificate.** For every \(g(z)=\sum_i g_i z^i\), the square-free part has degree 4 and Sturm variations \((4,0)\) at \((-\infty,0)\). More explicitly, all eight quartics have signs \(+,-,+,-,+\) at \(-\infty,-2,-1/4,-1/64,0\). Across the eight vectors, the respective minima of \(-g(-2)\), \(4^4g(-1/4)\), and \(-64^4g(-1/64)\) are \(13\,196\,723\), \(6\,858\,057\), and \(15\,744\,467\,703\). Thus each interval contains exactly one root \(z\). Each gives two distinct negative reciprocal zeros of \(H^*\), since \(x+x^{-1}=z^{-1}-2<-2\).

For each signing, the computation tested all \(2^{15}\) subsets for flatness by one-edge rank increases, then applied Propositions 4.6–4.7. Independent flag enumeration via Theorem 4.9 reproduced all eight distinct vectors. The intended rank gap did occur: the union of the three triangles was the unique subset with frame rank exceeding lift rank by two, \(9\) versus \(7\). Passing from lift to frame increased every gamma coefficient in every pair, but did not move any root across a common separator.
