REPORT:

**Conjecture 23 is false for \((n,k)=(72,23)\).** The explicit graph \(H\) below has trace prefix \((0,13680,642816)\), computed by integer adjacency-matrix multiplication. Every proposed join \(J=E_{49}\wedge S(95,46)\) has the same first two traces but \(a_3(J)\ge642828\). Thus \(H\) is strictly smaller at the first differing trace.

**Construction.** Start with \(K_{48,48,48}\) on parts \(0\!:\!47,\ 48\!:\!95,\ 96\!:\!143\) (inclusive). For each \(i=0,\ldots,23\), delete the edges
\[
(i,48+i),\qquad (72+i,96+i),\qquad (120+i,24+i).
\]
These edges form a perfect matching, so \(H\) is 95-regular on 144 vertices. Each deleted edge destroys 48 triangles, and no triangle contains two matching edges. Hence \(T(H)=48^3-72\cdot48=107136\), confirming \(a_3(H)=6T(H)=642816\).

**Certificate for every join.** Let \(S\) be any 46-regular graph on 95 vertices. For every partition \(X,Y\), subtracting the degree sums gives
\[
2|e(X)-e(Y)|=46\bigl||X|-|Y|\bigr|\ge46.
\]
Thus every partition has at least 23 internal edges. Deleting three edges cannot make \(S\) bipartite.

A triangle-free nonbipartite graph on 95 vertices has minimum degree at most 38: take a shortest odd cycle of length \(g\ge5\). It is chordless, and no outside vertex can have three or more neighbors on it. Otherwise the cyclic gaps between its neighbors are all at least two, and some gap is odd and at most \(g-4\), giving a shorter odd cycle through that vertex. Summing degrees on the cycle therefore gives \(g\delta\le2\cdot95\). It follows that \(S\) contains a triangle and, after deleting its three edges, still contains a triangle: the remaining graph is nonbipartite with minimum degree at least \(44>38\). The two triangles are edge-disjoint.

For either chosen triangle \(C\), let \(q_v\) count the neighbors of \(v\) in \(C\), in the original \(S\). Summing common-neighbor counts over the three edges of \(C\) gives
\[
\sum_v \binom{q_v}{2}\ \ge\ \sum_v(q_v-1)=3\cdot46-95=43.
\]
This counts \(C\) three times and every other triangle sharing an edge with \(C\) once, so there are at least 41 distinct triangles in that set. The sets for the two chosen triangles overlap in at most nine: each common member contains one edge from each chosen triangle, and each of the \(3\cdot3\) pairs of distinct edges determines at most one triangle. Hence \(T(S)\ge2\cdot41-9=73\).

Finally, \(J\) is also 95-regular on 144 vertices, so both graphs have \(a_1=0\) and \(a_2=144\cdot95=13680\). Each of the 49 independent vertices contributes one triangle per edge of \(S\), giving the exact comparison
\[
a_3(J)-a_3(H)
=6\left(49\cdot\frac{95\cdot46}{2}+T(S)-107136\right)
=6(T(S)-71)\ge12>0.
\]
This excludes every choice of \(S(95,46)\) without needing to identify a trace-minimal one.
