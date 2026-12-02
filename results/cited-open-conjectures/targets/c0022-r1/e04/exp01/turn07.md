REPORT:
**No realized counterexample survived.** Starting from 213 distinct realized quotient arrays, I screened 1,815 admissible nonbipartite double-cover arrays. At 52 interior indices across 27 arrays, the score strictly beat both endpoints. All 27 came from flag graphs of generalized polygons, and all 27 forced a nonintegral eigenvalue multiplicity.

For example, take the flag graph of the split Cayley hexagon of order 7. Its proposed diameter-12 double has \(b=(14,7,7,7,7,7,1,1,1,1,1,1)\) and \(c\) the reverse of \(b\). Isolating \(\theta_1\) as the largest root of the leading six-layer block and applying recurrence (7) gives the exact bounds
\[
10162<1000D(10,11)<10163,\qquad
1802<1000D(10,12)<1803.
\]
Thus **the same index \(i=10\) wins both comparisons**. But the same root isolation gives
\[
3132<\frac{\sum_{j=0}^{12} k_j}{\sum_{j=0}^{12} k_j u_j(\theta_1)^2}<3133.
\]
By (6) this quotient must be the integer multiplicity of \(\theta_1\). No graph realizes the array.

Larger families showed why checking the lift matters. Formal wins occurred for binary square bilinear-forms quotients at every tested rank \(13\)–\(32\), for **7,456,536 of 7,456,567** screened Hermitian-forms arrays over \(\mathbb F_4\), and for binary symplectic dual-polar quotients at every tested rank \(12\)–\(40\). None admits the required connected lift. For both matrix families, balanced squares make the lifted steps commute, and short relations leave at most \(m^2\) independent involutions. An orbit therefore has at most \(2^{m^2}\) vertices, only half the required number. For the symplectic quotients, descending triangles and squares force every voltage to zero after fixing a spanning tree; at rank four this eliminated all 32,131 non-tree variables.

The hypothesis produces interior wins at the level of intersection arrays, but not graphs in the tested families. The evidence favors the endpoint conjecture without proving it in general.
