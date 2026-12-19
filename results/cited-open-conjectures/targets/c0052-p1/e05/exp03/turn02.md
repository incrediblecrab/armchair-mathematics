REPORT:

**No counterexample occurs in the 48 requested slices.** All 1,488 nonempty principal minors of the \(5\times5\) Newton-sum matrices were strictly positive. Independently of that screen, exact sign evaluations of the original slices certified **2,178 simple negative zeros**, exhausting their degrees.

For each row, all six suffix orders gave the indicated number of reciprocal pairs. The last column bounds \(65536(1+t_*)\), where \(t_*\) is the root in \((-1,0)\) closest to \(-1\), excluding the forced root at \(-1\) in odd degree.

| \(R\) | \(i\) | Slice degree \(d\) | Reciprocal pairs per slice | Bounds across suffix orders |
|---:|---:|---:|---:|---:|
| 40 | 13 | 31 | 15 | [14842, 14845] |
| 40 | 26 | 18 | 9 | [10874, 10878] |
| 64 | 21 | 47 | 23 | [10068, 10069] |
| 64 | 42 | 26 | 13 | [7752, 7754] |
| 96 | 32 | 68 | 34 | [3628, 3629] |
| 96 | 64 | 36 | 18 | [5694, 5696] |
| 128 | 42 | 90 | 45 | [2756, 2757] |
| 128 | 85 | 47 | 23 | [8553, 8554] |

**Exact root-count certificate.** Starting with the one-label formula for \((2R)\), I applied the three block insertions in suffix order and extracted \([x^{2i}y^{2j+1}z^{2(d-j)+1}]\) as the coefficient of \(t^j\), with \(d=R+4-i\). Put \(m=\lfloor d/2\rfloor\). For every slice \(S\), the reciprocal polynomial \(Q=S/(1+t)^{d-2m}\) was nonzero at \(-1\). Integer Horner evaluations certified \(m\) sign changes in \((-1,0)\). A single grid suffices to reproduce the count: use \(-1,0\) and \(-a/(32\cdot2^h)\) for \(16\le a\le31,\ 0\le h\le31\), in increasing order, omitting zero evaluations. Reciprocity gives another \(m\) distinct roots below \(-1\), exhausting \(\deg Q=2m\). The odd-degree slices each contribute one additional simple root at \(-1\).

The proposed collision is ruled out at these parameters: at fixed \(R,i\), permuting the suffix moved the nearest interior root by at most \(4/65536\). This supports real-rootedness for the tested slices, not a proof of the general conjecture.
