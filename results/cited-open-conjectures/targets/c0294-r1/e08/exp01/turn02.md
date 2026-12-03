REPORT:
**No counterexample.** The heavy-pair argument proves that every regular 5-partite tournament contains a \(k\)-balanced cycle for all \(r\) at or above the cutoffs below. For \(k=3,\ldots,8\), the exact cutoff from the stated rounded bin-size inequality is \(39(k-1)\).

| \(k\) | Cutoff \(R\) | Twice-excess at \(R-1\) | Twice-excess at \(R\) | Still open given the research log |
|---:|---:|---:|---:|:---|
| 3 | 78 | −40 | 182 | \(10\le r\le77\) |
| 4 | 117 | −232 | 216 | \(11\le r\le116\) |
| 5 | 156 | −430 | 390 | \(16\le r\le155\) |
| 6 | 195 | −954 | 410 | \(19\le r\le194\) |
| 7 | 234 | −1637 | 194 | \(25\le r\le233\) |
| 8 | 273 | −2448 | 164 | \(28\le r\le272\) |

**Four bins suffice, and four are sometimes necessary.** Enumerating all 64 labeled outside tournaments and all 16 anchor masks gave 544 successful combinations. The minimum number of directed spanning paths covering all successful masks was one for 24 tournaments, three for 16, and four for 24. For the matching count, regularity and AM–GM give each selected vertex conditional probability at most \(1/16\) of being a source, and likewise a sink. Thus at least \(3r^5/8\) full transversals are successful. The outside tuples partition into \(r^3\) matchings by the key \((y-x,z-x,w-x)\bmod r\); within each matching every coordinate occurs exactly once. Some matching therefore has at least \(S=\lceil3r^2/8\rceil\) successful anchor incidences.

**Why the certificate forces an actual cycle.** Two anchors sharing a bin can be joined in either order through its directed spanning path. If one bin contains a path on \(k\) distinct anchors in the heavy-pair graph, reserve its tuple for closure. Each of the \(k-1\) path edges has at least \(k\) supporting tuples, so a fresh tuple can be chosen even at the last edge, when at most \(k-1\) are forbidden. The resulting directed cycle uses \(k\) distinct anchors and \(k\) disjoint outside tuples: exactly \(k\) vertices per class.

Otherwise, Erdős–Gallai bounds the heavy pairs in each size-\(d\) bin by \((k-2)d/2\), and each light pair occurs at most \(h=k-1\) times. Trim to \(S\) incidences, pad to \(B=4r\) bins, and write \(S=Bq+t\), \(0\le t<B\). Integer convexity then makes the following twice-excess nonpositive in the absence of a cycle:
\[
E=(B-t)q(q-h)+t(q+1)(q+1-h)-hr(r-1).
\]
The exact scan through \(r=40h\) found \(E>0\) precisely from the tabulated cutoff onward, with no earlier passes. For every \(r\ge40h\), ordinary convexity gives \(256E/r\ge9r^2-352hr+256h>0\), certifying the entire tail. The hypothesis thus rules out counterexamples in these ranges; a nonpositive excess below them is not evidence of one.
