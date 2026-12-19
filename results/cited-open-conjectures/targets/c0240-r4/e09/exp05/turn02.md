REPORT:
No counterexample. The largest family in the specified search had **7,732 members**, exactly **25,036 short** of the 32,768 obtained by fixing one translate. This rules out the proposed construction for all three cycle lengths, not the general conjecture.

I tested every admissible ordered shift progression for each of the 26 affine classes of non-affine-interval two-run sets \(B\). The profile counts below are disjoint and come from one maximizer per row.

| Cycle length | Cases tested | Maximum size | Centered edge only | Cover only | Both |
|---:|---:|---:|---:|---:|---:|
| 7 | 9,152 | 7,696 | 7,640 | 16 | 40 |
| 9 | 8,008 | 7,710 | 7,707 | 1 | 2 |
| 11 | 6,864 | 7,732 | 7,731 | 0 | 1 |

All three displayed maxima use \(B=\{0,1,2,3,4,5,6,8\}\) and \(t_i=a+2i\bmod 23\), \(0\le i<r\), with \(a=14,10,6\) respectively and center shift zero. I counted exact profiles by superset Möbius inversion of \(2^{23-|\bigcup_{j\in J}(B+j)|}\), then independently reproduced every profile weight for these three examples by checking all \(2^{23}\) ground subsets directly.

The maximum rose by only 36 members from length 7 to 11. At the length-11 maximizer, the cover condition added **no** member beyond the centered-edge condition: every accepted set already contained \(B\) itself.
