REPORT:
**No centrally symmetric counterexample exists at \(p=11\) or \(13\).** The exact minimum is \(17=p+6\) at \(11\) and \(15=p+2\) at \(13\).

| \(p\) | Normalized completions before pruning | Completions with \(d\le p\) | Completions attaining the minimum |
|---:|---:|---:|---:|
| 11 | 218,791 | 0 | 516 |
| 13 | 218,222,915 | 0 | 1 |

The search is exhaustive: odd cardinality forces the center to belong to the set. After translating it to \(0\), nonplanarity provides three independent antipodal representatives that can be sent to \(e_1,e_2,e_3\). Adding pairs cannot remove directions, so pruning preserves every completion below the search cap.

**At \(p=13\)** the unique normalized minimizer is \(\{0\}\cup He_1\cup He_2\cup He_3\), with \(H=\{1,5,8,12\}\). Normalizing all 78 unordered differences gives the three axes and \(e_i+h e_j\) for \(i<j,\ h\in H\): exactly 15 directions.

**At \(p=11\)** one minimizer is \(\{0,\pm e_1,\pm e_2\}\cup\{h e_3:h\in S\}\), with \(S=\{\pm1,\pm2,\pm3\}\). Its 55 unordered differences give the three axes, \(e_1\pm e_2\), and \(e_i+h e_3\) for \(i=1,2,\ h\in S\): exactly 17 directions. Both witnesses contain the standard affine frame, of determinant \(1\).

Thus the two-direction gap above the counterexample threshold is sharp at \(13\); rearranging antipodal pairs cannot close it at either prime.
