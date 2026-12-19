REPORT: No counterexample. The exact search ruled out a 137th hive at scale 15 for **every rank-seven boundary with exactly three noncollinear integral base hives**, without a cutoff on partition sizes. Consequently, every such boundary follows \(H(M)=\binom{M+2}{2}\) for all \(M\ge1\).

Eight integer infeasibility checks reduced the search to triangles formed by pairs from 4,108 signed indicator moves. Up to symmetry and choice of anchor, there were 1,390,374 triangle shapes. Of these, 1,370,723 already forced a fourth base hive. The remaining 19,651 split into two groups:

| Shapes | Scale-15 result |
|---:|---|
| 6,384 | An extra hive existed at the componentwise minimum rhombus slacks, but **no actual hive boundary** could meet those slacks while retaining exactly three base hives. |
| 13,267 | The minimum slacks gave exactly the 136 base sums. The search also excluded an extra hive at every compatible enlargement retaining base count three. |

Scale 15 is decisive: the stretching polynomial has degree at most 15 and agrees with the triangular law at zero. If it differed, an extra hive would occur at some \(m\le15\). Adding \(15-m\) copies of a base vertex maximizing a separating linear functional would preserve that discrepancy at scale 15.

The proposed fourth-hive mechanism is therefore **ruled out in rank seven**. This supports KTT but does not settle higher ranks.
