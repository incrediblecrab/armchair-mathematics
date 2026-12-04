REPORT:

**No counterexample occurs in the six strips.** The smallest count was **3,512** distinct 15-point zero-sum subsets, attained by a unique 29-set in the \((a,s)=(3,0)\) strip.

Each specified container has **34 points**, not 33: eleven double columns and four triple columns give \(11\cdot2+4\cdot3=34\). I tested all \(\binom{34}{5}=278{,}256\) five-point deletions per container to reach the conjectured threshold of 29, and all \(\binom{34}{4}=46{,}376\) literal four-point deletions. The table gives one minimizing deletion set for each exact minimum.

| \((a,s)\) | 29-point minimum | Five points deleted | 30-point minimum | Four points deleted |
|---|---:|---|---:|---|
| \((3,0)\) | 3,512 | (0,0), (3,0), (5,0), (13,3), (14,3) | 19,164 | (0,0), (4,0), (5,0), (14,3) |
| \((3,8)\) | 42,974 | (12,3), (13,3), (13,4), (14,3), (14,4) | 208,680 | (13,3), (13,4), (14,3), (14,4) |
| \((5,0)\) | 71,893 | (0,0), (1,0), (2,0), (3,0), (13,5) | 248,703 | (0,0), (1,0), (2,0), (3,2) |
| \((5,8)\) | 103,542 | (0,0), (11,5), (12,5), (13,5), (14,5) | 248,471 | (0,0), (12,5), (13,5), (14,5) |
| \((7,0)\) | 146,494 | (7,2), (9,3), (11,4), (12,4), (14,5) | 456,804 | (7,2), (9,3), (12,4), (14,5) |
| \((7,8)\) | 139,849 | (1,2), (2,2), (4,3), (6,4), (8,5) | 479,977 | (0,1), (1,2), (6,4), (8,5) |

The integer count tables tracked subset size and both coordinate sums modulo 15. For each listed minimizer, an independent recount split the retained points into two halves and paired subsets of complementary sizes and opposite residue sums; all twelve counts agreed.

At each fixed \(s\), the 29-point minimum increased with \(a\). This family is ruled out, but the computation does not determine \(g(C_{15}^2)\) for unrestricted sets.
