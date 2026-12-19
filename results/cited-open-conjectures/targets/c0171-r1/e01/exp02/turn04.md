REPORT:

**No counterexample exists in this overlay family.** For every \(d,\pi,t\) and every choice of positive integer stretches \(L_i\), the resulting graph satisfies \(R\ge\mathrm{rad}=\sum_i L_i\), with equality exactly when it is a cycle. This rules out the hypothesis, not counterexamples to the paper’s statement in other families.

The exact enumeration for \(2\le d\le7\) covered **35,158** parameter triples, optimizing all stretches for each. The minimum gap was zero for 5,918 triples and positive for the other 29,240. The smallest noncycle gap was \(2\sqrt6-4\). For example, take \(d=3,\ \pi=(2\ 3),\ t=2\). Here \(A_1=(2\sqrt6-5)/3<0\), so stretching helps. But at the optimum \(L=(2,1,1)\), all 12 edges have endpoint-degree product 6, giving \(R=2\sqrt6>4=\mathrm{rad}\).

**Certificate for all dimensions.** Put \(s=\sum_iL_i\). In the expanded cube, the identity path and its complement form an isometric cycle \(C\) of length \(2s\): its flip sequence is a permutation of the \(s\) bits repeated twice. Every vertex has a complement at Hamming distance \(s\), and every vertex lies on a monotone path of length \(s\) from zero to all ones. Thus \(\mathrm{rad}=s\). It remains to account for \(1/2\) of Randić weight per cycle vertex.

Layer vertices by ambient Hamming distance \(j\) from \(C\). Set \(p_0=1/3\) and \(p_j=2^{-j-2}\) for \(j\ge1\). On an edge from layer \(j\) to \(j+1\), credit the inner endpoint \(u\) with \(p_j/\sqrt{d_u}\) and the outer endpoint with the remainder. Ignore same-layer edges outside \(C\). On a cycle edge, writing \(x,y\) for the inverse square roots of its endpoint degrees, we have
\[
xy\ge (x+y)/\sqrt2-1/2
\]
because \((1/\sqrt2-x)(1/\sqrt2-y)\ge0\). Credit each endpoint its term \(x/\sqrt2-1/4\). At a cycle vertex with \(z=\sqrt{d_u}\), the credited surplus over \(1/2\), multiplied by \(z\), is
\[
\sqrt2+(z^2-2)/3-z=(z-\sqrt2)(z+\sqrt2-3)/3.
\]
This is zero at degree two and strictly positive at every higher integer degree.

It remains to check that no outside vertex has negative total credit. A layer-\(j\) vertex has at most \(B=5j+2\) neighbors that do not go outward. Indeed, fix a nearest cycle point \(c\). A non-outward flip moves toward some cycle point \(c'\) within Hamming distance \(j+1\) of the vertex. By isometry, \(c'\) is within \(2j+1\) steps of \(c\) along \(C\). The flip therefore uses one of the \(j\) bits differing from \(c\), or a bit on the two cycle arcs of length \(2j+1\) from \(c\). At layer one, at most three neighbors are inward: \(c\) and the two cycle points at cycle distance two from \(c\).

Write \(z=\sqrt{d_v}\). If \(p_{j-1}z\le1\), every incoming remainder is nonnegative. Otherwise each incoming remainder, multiplied by \(z\), is at least \(1-p_{j-1}z\). Using the neighbor counts above, the scaled total credit is at least
\[
\begin{cases}
(z^2-7)/8-3(z/3-1)=\big((z-4)^2+1\big)/8, & j=1,\\[2mm]
p_j\big((z-B)^2+B(2^{j+2}-5j-3)\big), & j\ge2.
\end{cases}
\]
Both bounds are positive: \(2^{j+2}-5j-3\) starts at 3 for \(j=2\) and increases. Summing credits gives \(R\ge |C|/2=s\). Any connected overlay larger than \(C\) has a cycle vertex of degree greater than two, making the inequality strict.
