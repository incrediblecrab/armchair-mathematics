REPORT:
**No counterexample among the 96 parameter choices.** The largest threshold family at each \(n\) was a proper subset of the boosted-ear star: it contained **zero** triangulations missing \((0,2)\). The best size fell from \(643{,}228/742{,}900\) of a star at \(n=16\) (86.6%) to \(66{,}201{,}006/129{,}644{,}790\) at \(n=20\) (51.1%) and \(5{,}668{,}499{,}625/24{,}466{,}267{,}020\) at \(n=24\) (23.2%). All three maxima occurred at \(h=8\).

Let \(q\) be the residue modulo 4 where \((i,i+3)\) has weight zero; its weight is one elsewhere. The \((i,i+2)\) weights are \((2,0,1,0)\), with \(h\) added at \(i=0\). Each vector below is in order \(h=1,\ldots,8\). Reflection \(i\mapsto 2-i\) fixes the boosted ear and exchanges \(q\) with \(3-q\).

| \(n\) | \(q\) | Exact \(M\) | Exact count of triangulations with \(w(T)>M\) |
|---:|:---:|:---|:---|
| 16 | 0, 3 | 10, 11, 11, 12, 12, 12, 12, 12 | 48801, 46437, 113971, 113789, 223648, 365034, 511635, 630285 |
| 16 | 1, 2 | 10, 11, 11, 12, 12, 12, 12, 12 | 74622, 71106, 149886, 149648, 257406, 401992, 536760, 643228 |
| 20 | 0, 3 | 13, 13, 14, 14, 15, 15, 15, 15 | 1765343, 5236437, 5176971, 12553561, 12549601, 25348126, 43851970, 66201006 |
| 20 | 1, 2 | 13, 13, 14, 14, 15, 15, 16, 16 | 3508285, 8411289, 8286263, 16968215, 16957853, 31113554, 31113422, 49646846 |
| 24 | 0, 3 | 15, 16, 16, 17, 17, 18, 18, 18 | 237045166, 224798568, 642263102, 640653728, 1534624718, 1534529337, 3154664815, 5668499625 |
| 24 | 1, 2 | 15, 16, 16, 17, 17, 18, 18, 19 | 483530356, 457326776, 1061254612, 1056344694, 2197822688, 2197363944, 4033440212, 4033427914 |

The scan computed \(M\) over all red/blue/unused assignments of positive-weight chords, forbidding same-color crossings by cyclic endpoint order, including across the wrap. Two chord-disjoint triangulations would induce such an assignment, so they cannot both score strictly above \(M\). The root-triangle recurrence counted each diagonal once and tracked \((0,2)\) separately; the coefficients summed to \(C_{n-2}\) overall and to \(C_{n-3}\) for triangulations containing that ear. This rules out the specified weighted thresholds, not the general conjecture.
