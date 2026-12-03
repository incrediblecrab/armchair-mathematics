REPORT:

**No counterexample among 77 distance relations from 13 realized intersection arrays.** Exactly 15 relations gave connected distance-regular graphs of diameter \(D\ge5\). Across those graphs there were 19 eligible interior indices \(D/2<i<D-1\). Every one lost strictly to **both** endpoints: all 38 signs of \(i^2(1-u_e)-e^2(1-u_i)\), for \(e=D-1,D\), were negative. Of the other relations, 30 were disconnected, 31 were connected but not distance-regular, and one was distance-regular of diameter 3.

For the two priority graphs, only \(j=1\) survived. Writing \(T_i=i^2(1-u_1)/(1-u_i)\), their exact scores were:

| Source | \(\theta_1\) | \(T_5\) | \(T_6\) | \(T_7\) | \(T_8\) |
|---|---:|---:|---:|---:|---:|
| Foster, \(r=\sqrt6\) | \(r\) | \((520-180r)/19\) | \((144-48r)/5\) | \((392-147r)/5\) | \((384-128r)/9\) |
| Ivanov–Ivanov–Faradžev | \(5\) | \(20/3\) | \(144/17\) | \(196/19\) | \(256/21\) |

**The length-22 binary Golay quotient gives a second \(D-1\) example, not an interior winner.** Shorten the extended binary Golay code on one coordinate and puncture a different coordinate; join cosets when their difference contains a unit vector. Both its distance-1 and distance-5 graphs have \(D=6\), \(\theta_1=8\), and \((T_4,T_5,T_6)=(28/3,35/3,126/11)\). Thus \(T_5-T_6=7/33>0\), but the only eligible interior score \(T_4\) is below even \(T_6\).

The full screen is below. The last column gives **source relation \(j\) → unique maximizing distance** for every survivor of diameter at least 5.

| Source | Intersection array \(\{b;c\}\) | \(j\to i_{\max}\) |
|---|---|---|
| Foster | \(3,2,2,2,2,1,1,1;\ 1,1,1,1,2,2,2,3\) | \(1\to8\) |
| Ivanov–Ivanov–Faradžev | \(7,6,4,4,4,1,1,1;\ 1,1,1,2,4,4,6,7\) | \(1\to8\) |
| Biggs–Smith | \(3,2,2,2,1,1,1;\ 1,1,1,1,1,1,3\) | \(1\to7\) |
| Dodecahedron | \(3,2,1,1,1;\ 1,1,1,2,3\) | \(1,4\to5\) |
| Desargues | \(3,2,2,1,1;\ 1,1,2,2,3\) | \(1\to5\) |
| Tutte 12-cage | \(3,2,2,2,2,2;\ 1,1,1,1,1,3\) | \(1\to6\) |
| Bipartite doubles of Hoffman–Singleton, Gewirtz, \(M_{22}\), Higman–Sims | \(k,k-1,k-\mu,\mu,1;\ 1,\mu,k-\mu,k-1,k\), respectively \((k,\mu)=(7,1),(10,2),(16,4),(22,6)\) | \(1\to5\) for each |
| Binary Golay, shortened once from extended length 24 | \(23,22,21,20,3,2,1;\ 1,2,3,20,21,22,23\) | \(1\to6\) |
| Binary Golay, shortened once and punctured once | \(22,21,20,3,2,1;\ 1,2,3,20,21,22\) | \(1,5\to5\) |
| Ternary Golay, shortened once from extended length 12 | \(22,20,18,2,1;\ 1,2,9,20,22\) | \(1\to5\) |

For each \(j\), I computed \(B_j=v_j(B_1)\) by recurrence (5), took breadth-first layers in its support, and checked that every original layer in a merged layer had identical neighbor counts into every target layer. For each survivor I used the **merged matrix’s own** second-largest distinct root, computed its cosines by (7), and determined signs by rational arithmetic or exact real-root isolation. The Golay source arrays were also verified directly on the cosets.

The sporadic-distance-relation hypothesis is ruled out for these arrays. The screen supports the endpoint conjecture but does not settle it in general.
