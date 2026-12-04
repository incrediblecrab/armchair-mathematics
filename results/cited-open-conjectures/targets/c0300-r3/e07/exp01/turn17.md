REPORT:

**No counterexample.** The census found exactly **36** connected, edge-maximal, triangle-free subcubic planar graphs on 32 vertices with \(\alpha=12\), up to isomorphism. **Every one has eight independent 12-sets covering each vertex exactly three times.** Sampling uniformly from those eight sets gives every vertex marginal \(3/8\); the reverse bound \(\chi_f\ge 32/12\) gives **\(\chi_f=8/3\)** on every host.

| Edges | 44 | 45 | 46 | 47 | 48 |
|---|---:|---:|---:|---:|---:|
| Edge-maximal hosts | 1 | 5 | 28 | 1 | 1 |

The census split on bridges and nontrivial two-edge cuts of the cubic kernel obtained by suppressing degree-two vertices. The cut cases used tight components of orders 8, 16, and 24, including disconnected residuals; their connected catalogs were independently regenerated from \(K_1\) and \(K_2\). The cut constructions yielded 25 distinct maximal hosts. Enumerating the simple 3-connected cubic kernels and their legal subdivisions supplied the other 11: ten subdivided hosts and one cubic host. As a cross-check, minimum-degree deletion from the 84 connected tight graphs in their downward closure gave 209 distinct residuals; legal reconstruction returned the same 84 graphs and the same 36 maximal hosts.

**The six-mark obstruction misses by exactly one unit of independent-set weight.** On every host,
\[
\min_{|T|=6}\alpha_{4+\mathbf1_T}=51,
\]
where a separator needs at most 50. For any six marks, the eight certified sets have \(6\cdot3=18\) marked incidences, so one contains at least three marks and weighs at least \(48+3=51\). Conversely, marking the endpoints of three disjoint edges attains 51: no independent set can take more than three of those endpoints. The unrestricted balance LP was also solved on **all** maximum-set columns and its solutions checked over the rationals. Uniform sampling from *all* maximum sets failed on all 36 hosts; it was the choice of distribution, not the marginal target, that failed.

**Rebuildable certificate for the unique cubic host.** It is \(GP(16,2)\), with edges \(a_i a_{i+1},a_i b_i,b_i b_{i+2}\), indices modulo 16. Take
\[
I=\{a_2,a_6,a_8,a_{11},a_{13},a_{15},\ b_0,b_1,b_4,b_5,b_9,b_{10}\}.
\]
Its eight shifts by \(0,2,\ldots,14\) are independent. In each of the four classes—outer even, outer odd, inner even, inner odd—the seed contains exactly three indices, so each vertex occurs in exactly three shifts. Exact enumeration gave \(\alpha=12\) and 1,444 maximum sets for this graph.

This rules out the stated order-32 hypothesis. It supports the conjectured fractional bound but does not prove it for arbitrary graphs.
