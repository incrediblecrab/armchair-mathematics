REPORT:

**H2 is excluded throughout \(10\le n\le16\).** All 43,185 eligible integer line histograms satisfying the pair budget passed, whether realizable or not. Every target \(M=N^*\) has **\(n-4\) distinct, strictly negative dual Chow zeros**. This supports Conjecture 7.3 but does not settle it.

Write \(H^*_M(x)=(1+x)^{n-4}G(x/(1+x)^2)\), with \(d=\lfloor(n-4)/2\rfloor\). The table gives an exact common-separator certificate. Each listed \(q\), in order \(j=1,\ldots,d-1\), gives a cut \(y=1/q\). The interior margin is the minimum of \((-1)^j q^dG(-1/q)\) over all cuts and eligible histograms in that row.

| \(n\) | Histograms | Cut denominators \(q\) | Min \(G(0)\) | Interior margin | Min leading coefficient |
|---:|---:|:---|---:|---:|---:|
| 10 | 255 | 8, 1 | 13 | 1,804 | 1,084 |
| 11 | 568 | 16, 2 | 25 | 16,166 | 29,080 |
| 12 | 1,223 | 32, 4, 1 | 25 | 102,062 | 49,917 |
| 13 | 2,580 | 32, 8, 1 | 43 | 430,802 | 1,968,141 |
| 14 | 5,369 | 64, 16, 4, 1 | 37 | 4,053,944 | 2,168,589 |
| 15 | 10,958 | 128, 16, 4, 1 | 59 | 66,733,041 | 142,566,238 |
| 16 | 22,232 | 128, 32, 8, 2, 1 | 81 | 322,471,824 | 385,441,728 |

Thus \(G(-y)\) alternates strictly from \(0\) through the cuts to \(+\infty\), forcing one simple root in each of \(d\) disjoint positive intervals. Each negative zero of \(G\) lifts to two distinct negative reciprocal zeros of \(H^*_M\); the only remaining zero is \(-1\) when \(n\) is odd.

I computed the uniform baseline \(G_2\) and each single-line \(G_h\) from dual flats grouped by their sizes inside and outside the line. The first two points of a permutation determine the unique line that can delay the third rank jump. Reversing and complementing rank words, then using flag-count linearity, gives \(G=G_2+\sum_{h\ge3}b_h(G_h-G_2)\). An independent flag-\(h\) computation and exhaustive histogram enumeration gave the margins above. As a direct mixed-line check, the ten-point matroid with long lines \(01234,0567,158,268,379,489\) gave dual \(H^*\) coefficients \((66,5672,47840,92330,47840,5672,66)\), exactly matching the histogram formula.

The distinction that mattered was **integrality, not realizability**: the continuous pair-budget simplex passed the common-cut test through \(n=14\), but its pure longest-line vertex had only three distinct positive roots of \(G(-y)\) out of degree five at \(n=15\), and four out of degree six at \(n=16\). Neither fractional vertex is a matroid histogram.
