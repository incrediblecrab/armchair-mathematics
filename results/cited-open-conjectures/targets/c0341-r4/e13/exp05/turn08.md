REPORT:
**No counterexample found.** At \(k=6\), every lift tested exhaustively satisfied \(\chi_f\le 13/6\). The closest **exactly priced** example had \(\chi_f=106/49=13/6-1/294\). At \(k=2\), the Jones-tight construction cannot win with unit weights.

**\(k=6\).** I enumerated the prescribed 12-edge hits: two disjoint three-vertex paths and eight disjoint edges in the dual, checking separating as well as facial 13-cycles. Counts are by seed and choice of chains, not by isomorphism class.

| Seeds tested exhaustively | Eligible lifts | Mapped to \(C_{13}\) | Did not map |
|---|---:|---:|---:|
| 6 facial doubles | 17,076 | 17,076 | 0 |
| 16 first flips of one double | 56,248 | 51,876 | 4,372 |

Subdivision preserved simplicity and planarity. Every old 13-cycle was hit, and a face hit once became a 15-cycle, so the lifts had odd girth exactly 15. All 56,248 flip hits also left a longer odd cycle untouched. A \(C_{13}\)-map certifies a \((13:6)\)-coloring. For **all 4,372 nonmaps**, exact maximum-weight independent-set pricing and matching rational coloring certificates gave:

| Exact \(\chi_f\) | Lifts |
|---|---:|
| \(106/49\) | 2,680 |
| \(80/37\) | 1,572 |
| \(147/68\) | 120 |

Thus failure to map was not evidence of a fractional violation. In a closest example the old weights gave \((W,A,C)=(90,41,8)\). The lift had total weight \(106\) and exact optimum \(49\): the required strict margin was \(6(106)-13(49)=-1\).

**Rebuildable near miss.** The weight-one support in that lift is itself a planar graph of odd girth 15 with 106 vertices, independence number 49, and a \((106:49)\)-coloring by restriction. Start with branch vertices \(0,\ldots,23\). For each pair below add a path of the indicated edge length, with fresh private interiors; add nothing else.

```text
length  endpoint pairs
 1      0-1 0-3 1-2 2-3 2-4 3-15 5-6 5-7 6-8 7-8 8-13
        10-11 10-23 11-12 12-23 14-16 16-17 16-18 17-19 18-19 20-22 21-23
 2      9-10
 3      3-14 4-5 4-9 9-13 15-16 20-21 22-23
 5      5-12
 6      0-13
 7      1-19
 9      11-20
11      14-15 21-22
13      6-7 17-18
```

**\(k=2\).** There is an obstruction stronger than the proposed numerical screen. A Jones-tight seed with \(n=3q+2\) and \(\alpha=q+1\) attains Theorem 3 by uniform weights. It is 2-connected: otherwise the fractional chromatic number is the maximum over smaller blocks, each strictly below the tight value. It has no facial square, since folding one would likewise give a smaller triangle-free planar graph with a strictly smaller upper bound. Hence every face has length at least five and Euler gives \(m\le5q\). Conversely, Lemma 1 gives an odd-cycle edge cover of size at most \(m/5\); deleting one endpoint per cover edge leaves a bipartite graph, so \(2\alpha\ge n-m/5\), forcing \(m\ge5q\). Equality makes all \(2q\) faces pentagons. Hitting them needs **at least \(q\) edges**, whereas a strict unit-weight certificate needs **at most \(q-2\)**. For \(q=5,6,7\) the respective comparisons are \(5>3,\ 6>4,\ 7>5\).

The Jones unit-weight route is therefore ruled out. The prioritized \(k=6\) pattern is ruled out for the listed seeds **even with unrestricted weights**, but the computation does not settle other flips, other hit patterns, or Conjecture 1 in general.
