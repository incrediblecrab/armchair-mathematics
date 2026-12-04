REPORT:

Every length-68 sequence supported on ten distinct points in \(C_9^4\) has a 36-term zero sum. The ten-point hypothesis holds. Together with the earlier small-support exclusion, this means a counterexample at \((q,r,k)=(9,4,4)\) would need **at least eleven distinct points**. The general conjecture remains open.

The exact census tested every weight placement on one representative of each affine cap orbit. A *miss* means that no twelve disjoint triple tokens sum to zero, not that the original sequence lacks a 36-term zero sum.

| Profile (active residues, doubled residues) | Placements tested | Triple-only misses | Minimum certified indexed 36-term witnesses on a miss |
|---|---:|---:|---:|
| (8,8) | 33 | 1 | 1,344 |
| (9,7) | 3,276 | 16 | 4,896 |
| (10,6) | 56,070 | 94 | 13,248 |
| (10,7) | 32,040 | 0 | — |

**All 111 misses were resolved for every lift.** Each has 16 tokens, so the ten multiplicities have remainders summing to \(68-3\cdot16=20\) modulo-three decomposition: every point has exactly two copies left after forming its triples. Reserve two such copies at one point per active residue. In every miss, the computation found six reserved indices whose residues sum to zero, and found that the ten-token sums cover **all 81 residues** in \(\mathbb F_3^4\). Thus, whatever the lifts, the six terms sum to some \(3u\) modulo 9; ten disjoint whole triples of residue sum \(-u\) supply the remaining 30 terms. For every \((10,7)\) placement, deleting one token from a doubled residue already gave a successful \((10,6)\) placement.

As an independent indexed-DP check, take the points
\[
0,e_1,e_2,e_3,e_4,(1,1,0,0),(1,0,1,0),(0,1,1,0),(2,1,0,1),(2,0,1,1)
\]
with multiplicities \((5,8,8,8,8,5,5,5,8,8)\). This triple-only miss has exactly \(A_{68}(36,0)=116{,}953{,}805{,}626{,}224\). One witness takes \((5,7,7,3,6,2,3,0,0,3)\) copies, with integer sum \((18,9,9,9)\).
