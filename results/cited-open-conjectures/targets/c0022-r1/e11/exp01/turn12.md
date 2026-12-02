REPORT:

**No counterexample was found. Every connected union of two or more transpose-closed orbital blocks in the tested actions had diameter at most four.** The search accounted for 4,016 unions across 21 action presentations: 76 were disconnected, 3,931 had diameter at most four, and nine had larger diameter. All nine were single orbitals. Seven failed distance-regularity; the remaining two were presentations of the same graph, whose unique maximizer is \(i=d=8\).

The counts below include the empty union in each action. Repeated presentations are counted separately, not claimed as distinct graphs.

| Group | Exhausted actions: degree (rank) | Disconnected | \(d\le4\) | \(d\ge5\) |
|---|---|---:|---:|---:|
| \(M_{11}\) | \(M_{11}/(11{:}5)\): 144 (6) | 2 | 14 | 0 |
| \(M_{12}{:}2\) | Sextets: 396 (7); triples: 440 (9); octads, dodecad pairs, sextets and trios: four presentations of degree 495 (8) | 21 | 806 | 5 |
| \(M_{22}\) | Two oriented dodecad orbits and their complementary-pair presentation: 672 (6) each | 3 | 93 | 0 |
| \(M_{22}{:}2\) | Octads: 352 (6); dodecad pairs: 672 (6); dodecads: 1,344 (12) | 38 | 2,072 | 2 |
| Lifts of \(M_{22}\) and \(M_{22}{:}2\) | Triple cover on 990 vertices: ranks 13 and 9 | 4 | 506 | 2 |
| \(Co_0\) | \(Co_0/Co_2\): 196,560 (7) | 2 | 62 | 0 |
| \(Co_2\) | \(Co_2/McL\): 47,104 (6); oriented orthogonal minimal vectors: 93,150 (8) | 3 | 157 | 0 |
| \(Co_3\) | \(Co_3/M_{23}\): 48,600 (8) | 1 | 127 | 0 |
| \(Co_1\) | \(Co_1/(2^{11}{:}M_{24})\): 8,292,375 (6); \(Co_1/Co_3\): 8,386,560 (7) | 2 | 94 | 0 |

The enumeration used integer orbital multiplication tables. A branch was pruned only when every orbital was reachable in four steps; disconnected unions were still extended. For \(M_{11}\), all 39 conjugacy classes of subgroups were checked for eligibility: the degree-144 action was the only multiplicity-free one of rank at least six.

**Exact certificate for the distance-regular survivor.** Start with the disjointness graph on the 330 extended binary Golay octads avoiding coordinates 22 and 23. Its cyclic triple cover is reproducible without assuming an intersection array: set the \(\mathbb F_3\) edge voltages to zero on a spanning tree and impose zero voltage around cycles of length at most seven. The resulting system had rank 825 on 826 variables. Either nonzero solution gives the same cover up to negating the fiber coordinate. Direct shell counts gave
\[
\{7,6,4,4,4,1,1,1;\;1,1,1,2,4,4,6,7\}.
\]
The layer characteristic polynomial is
\[
t(t-7)(t-5)(t-4)(t-1)(t+3)(t+4)(t^2+t-8),
\]
so \(\theta_1=5\). The cosine recurrence gives
\[
(u_0,\ldots,u_8)=(1,5/7,3/7,1/7,0,-1/14,-3/14,-5/14,-1/2).
\]
Thus the four scores in (2) are
\[
(R_5,R_6,R_7,R_8)=\left(\frac{20}{3},\frac{144}{17},\frac{196}{19},\frac{256}{21}\right).
\]
Both eligible interior indices lose to **both** endpoints: \((D(5,7),D(5,8))=(-130/7,-435/14)\) and \((D(6,7),D(6,8))=(-149/14,-166/7)\).

The seven other long-diameter cases fail the paper’s definition directly. In the two diameter-five \(M_{22}{:}2\) graphs, the number of neighbors back toward the root in shell 2 took values \(6\) and \(12\) at valency 66, and \(10\) and \(2\) at valency 55. In the five diameter-six \(M_{12}{:}2\) presentations, the backward count varied in shell 4 or 5. The union hypothesis is therefore ruled out for the listed actions; this supports, but does not prove, the endpoint conjecture.
