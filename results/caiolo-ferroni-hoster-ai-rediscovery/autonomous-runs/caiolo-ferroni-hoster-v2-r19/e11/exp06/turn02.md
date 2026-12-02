REPORT:

No counterexample among the 14 specified rank-two gluings. All have rank nine, and each dual Chow polynomial has **eight distinct strictly negative zeros**. The interface map changes the polynomial, but all ten distinct gamma quartics share the same root separators.

**Exact certificate.** Every quartic \(\Gamma\) has signs \((+,-,+,-,+)\) at
\[
0,\quad -1/14,\quad -1/3,\quad -1,\quad -6,
\]
respectively. Thus each intervening interval contains exactly one simple root. Independently, every quartic has Sturm variations \((4,0,0)\) at \((-\infty,0,+\infty)\). Since \(H^*(x)=(1+x)^8\Gamma(x/(1+x)^2)\), each negative gamma root gives two distinct negative reciprocal zeros of \(H^*\).

| Interface map | Rank-eight transversals out of 512 | Gamma coefficients, constant first |
|---|---:|---|
| Identity over \(\mathbb F_7\) | 126 | 2170, 540413, 8366226, 17705621, 3055360 |
| \(g_0\) | 64 | 4229, 993113, 15119199, 31976459, 5581036 |
| \(g_1\) | 81 | 4287, 1008015, 15327182, 32334121, 5622884 |
| \(g_2\) | 109 | 4259, 994183, 15001934, 31373609, 5400676 |
| \(g_3\) | 101 | 4192, 974835, 14689407, 30707211, 5287404 |
| \(g_4\) | 55 | 4013, 927659, 14007378, 29462705, 5122180 |
| \(g_5\) | 35 | 3883, 890939, 13428788, 28267125, 4927380 |
| \(g_6\) | 51 | 4017, 929635, 14053842, 29599921, 5153924 |
| Binary: \(\{g(e_1),g(e_2)\}=\{f_1,f_2\}\) (2 maps) | — | 1442, 303550, 4258503, 8438072, 1394487 |
| Binary: other 4 maps | — | 1328, 275144, 3883887, 7779862, 1300617 |

I computed subset ranks by subtracting the dimension of the shared boundary trace, then retained a subset as a flat exactly when every single-element addition raised its rank. On those flats I solved \(QH^*=R\) by integer incidence convolution, with \(Q_j=(-1)^j(1+x+\cdots+x^j)\) and \(R_j=(-x)^j\) for rank difference \(j\). The \(\mathbb F_7\) computation used all \(35\cdot56\) occupancy pairs with labeled superset multiplicities; it recovered both predicted transversal counts. For the binary seed I deleted \(e_1,e_2\) on the spike and \(f_1,f_2,f_1+f_2\) on the wheel.

The common separators rule out both specified seeds as counterexamples; they do not prove Conjecture 7.3 for other matroids.
