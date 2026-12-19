REPORT:

**No counterexample found.** Using the supplied lower-rank exclusion for factorizing Horn equalities, the remaining rank-eight search can be restricted to **Horn-strict triples of total wall cost at most 13, with cost at most 9 on each partition**. This restriction has no partition-size cutoff. The tangent-cone hypothesis remains promising, but neither it nor the unrestricted stretching conjecture is settled.

Here a block of \(b\) equal parts in an eight-part padded partition contributes \(\binom b2\) to its wall cost. The computation covered all 43,142 symmetry classes of gap patterns at total costs 14–17: 4,049 forced a factorizing Horn equality; for the other 39,093, exact integer-displacement constraints ruled out a Horn-strict fiber with at most three hives. At costs at least 18, all 18,897 maximal permitted-gap patterns were covered by factorization, a dimension bound, or a four-hive certificate. At costs at most 13, all 503 classes with a single-side cost at least 10 were excluded.

Two direct counts checked the planar failure condition. Among 16,447 effective binary-gap representatives, exactly 1,648 had base coefficient three. Every one had tangent span two, lineality zero at all three integer hives, and exact doubled count six. Separately, the normalized three-column search found 25,247 coefficient-three cases among 609,999 clipped gap cases; all had dimension two and no relative-interior integer hive. Thus these cases follow the binomial branch at **every** stretch, not just at \(M=2\).

**The four-hive threshold is sharp.** Take
\[
(\lambda;\mu;\nu)=
((2,2,1,1,0,0,0,0);(3,2,2,1,1,1,0,0);(4,3,3,2,1,1,1,1)).
\]
Its complete reverse-row LR word list is `1123123456`, `1123142356`, `1123231456`, `1123241356`. Let \(N_{ij}\) count letter \(j\) in skew row \(i\). In those four words, \((N_{5,2},N_{4,3},N_{3,2})\) equals \((0,0,0),(1,0,0),(0,1,1),(0,0,1)\). The three differences have determinant one, so the hive fiber has dimension at least three. It meets the span test with **exactly four** integer hives—not three.
