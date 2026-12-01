REPORT:

**H2 yields no counterexample.** All 183 eligible hyperplane pairs give rank-9 dual matroids whose dual Chow polynomials have eight distinct negative zeros. The incompatible characteristic requirements do not break root separation in this family.

After adjoining \(p,q\), I found 47 hyperplanes, including 13 containing only \(p\) of the two new points and 16 containing only \(q\). Of the eligible mixed pairs, 63 had intersection rank zero and 120 had intersection rank one. They formed 37 orbits under permutations of vertices \(2,3,4\).

There were exactly six polynomials. The table gives \(g\) in ascending coefficient order, with \(H^*(x)=(1+x)^8g(x/(1+x)^2)\). Dual-flat flag enumeration and the independent subflat recursion agreed on every orbit.

| Pairs | \(g_0\) | \(g_1\) | \(g_2\) | \(g_3\) | \(g_4\) |
|---:|---:|---:|---:|---:|---:|
| 6 | 351 | 117233 | 2055157 | 4768748 | 894920 |
| 39 | 357 | 120050 | 2113306 | 4917716 | 925025 |
| 24 | 359 | 121017 | 2134441 | 4974366 | 936742 |
| 39 | 363 | 122867 | 2171455 | 5066684 | 955130 |
| 57 | 365 | 123834 | 2192590 | 5123334 | 966847 |
| 18 | 367 | 124801 | 2213725 | 5179984 | 978564 |

**Exact certificate.** The coordinatewise minima of
\[
\bigl(g_4,\;-g(-1),\;3^4g(-1/3),\;-16^4g(-1/16),\;g(0)\bigr)
\]
were \((894920,1935553,1948229,2320764,351)\). Thus the same three rational cuts isolate four distinct negative roots for every quartic. Each lifts to two negative reciprocal roots of \(H^*\). Independently, every square-free Sturm computation gave degree four and variations \((4,0)\) at \((-\infty,0)\).

**Why the proposed interaction failed.** With \(s\) free, the control was \(g_\varnothing=(369,125789,2236957,5248592,994436)\). With \(s\) incident to both hyperplanes rather than just one, the mixed difference \(g_{A,B}-g_A-g_B+g_\varnothing\) was exactly zero for all 183 pairs. The reason is visible on subset chains: a rank change from the free control requires the old part of a primal subset containing \(s\) to span exactly \(A\) or exactly \(B\). Nested subsets cannot span both incomparable hyperplanes. This carries over to dual flag counts: testing closure of each flag member inside the next by inclusion–exclusion inserts only intermediate subsets, so each term still probes a single nested chain of primal complements. The two incidences therefore contribute additively despite changing the hyperplane intersection. This exhausts H2 and supports, but does not prove, Conjecture 7.3.
