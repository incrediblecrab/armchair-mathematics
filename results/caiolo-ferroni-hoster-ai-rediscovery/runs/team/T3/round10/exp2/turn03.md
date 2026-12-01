REPORT:

**H2 is ruled out for all six requested parameter pairs.** Every one of the 3,676 integer block-count profiles allowed by the triple-count bounds gave a gamma polynomial \(G\) with positive coefficients and strictly positive discriminant. More strongly, every **real** profile in those six polytopes gives an \(H^*\) with only simple, strictly negative zeros. No block-placement assumption is needed. This supports Conjecture 7.3 for the tested family, not for matroids in general.

The table gives the no-block gamma vector in ascending degree and the minimum discriminant of \(G\) over the integer profiles, including profiles that might not be realizable.

| \(n\) | \(m\) | \(G_0\) coefficients | Integer profiles | Minimum discriminant |
|---:|---:|---|---:|---:|
| 8 | 2 | (85, 2959, 5810) | 177 | 1770160 |
| 8 | 3 | (129, 9921, 47333, 14248) | 277 | 8179168109888212 |
| 8 | 4 | (192, 31455, 306195, 317038) | 326 | 3096973075515777677 |
| 9 | 2 | (146, 4883, 9362) | 426 | 5326065 |
| 9 | 3 | (231, 17025, 79356, 23483) | 958 | 83457602364385701 |
| 9 | 4 | (360, 56332, 535649, 545471) | 1512 | 35334063959873729760 |

**Single-block effects.** The entries below are \(-\Delta_j\): subtract the indicated vector for each block containing \(j\) marks. Blocks with fewer marks reduced every coefficient more strongly, but the changes were not proportional.

| \(j\) | \(m=2\) | \(m=3\) | \(m=4\) |
|---:|---|---|---|
| 0 | (4, 169, 348) | (8, 719, 3546, 1082) | (16, 2980, 29618, 30912) at \(n=8\); (16, 2977, 29589, 30872) at \(n=9\) |
| 1 | (2, 96, 218) | (4, 405, 2130, 680) | (8, 1671, 17470, 18822) |
| 2 | (1, 52, 136) | (2, 218, 1252, 422) | (4, 897, 10012, 11236) |
| 3 | — | (1, 114, 720, 272) | (2, 468, 5604, 6668) |
| 4 | — | — | (1, 240, 3072, 3968) |

I computed these vectors from flat flags by Theorem 4.9 and independently recovered every baseline and single-block \(H^*\) from stretched bases by Theorem 4.1. The effects add because two blocks affecting the same nested chain would have to share at least three fully selected originals.

**Exact root certificate.** Let \(k=\deg G\). Across all 88 vertices of the six rational profile polytopes, the constant coefficient was at least \(54\), the leading coefficient at least \(2614\), and
\[
-16^kG(-1/16)\ge 8010.
\]
For every cubic vertex, \(8G(-1/2)\ge18540\) as well. These are affine inequalities in the block counts, so they hold throughout each polytope. The signs at \(0,-1/16,-\infty\) separate both quadratic roots; inserting \(-1/2\) separates all three cubic roots. Each negative gamma root lifts to two distinct negative reciprocal zeros of \(H^*\), with one additional zero at \(-1\) when \(m=2\) or \(4\).

The minimum discriminant at \((8,4)\) is **attained by a matroid**: label the originals by \(\mathbb F_2^3\), forbid its 14 affine planes, and stretch the four elements of one plane. Its profile is \((1,0,12,0,1)\). Direct recomputation gave
\[
H^*(x)=127(1+x^7)+18360(x+x^6)+243383(x^2+x^5)+786564(x^3+x^4).
\]
Thus even this realized extremum retains the same strict root separators.
