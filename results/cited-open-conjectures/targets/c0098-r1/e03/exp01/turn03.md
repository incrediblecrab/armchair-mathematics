REPORT:
**No admissible planar core extends to a counterexample at \(p=17\).** Using the supplied collinear-triple reduction, the search exhausts all possible richest-line sizes. Thus every nonplanar set of 17 points in \(\mathbb F_{17}^3\) determines at least 18 directions. This supports the conjecture but does not settle it for other primes.

Of 9,210 normalized cores passing the initial bounds, only one survived the combined direction budget for planes through the axis. Counts below are for cores containing \(e_2\), not affine-equivalence classes of cores.

| Axis set | Initial cores by size \(m\) | After combined plane budget | Extending to 17 points |
|---|---|---:|---:|
| \(\{0,1,2\}\) | \(7:1328,\ 8:2655,\ 9:57\) | 0 | 0 |
| \(\{0,1,3\}\) | \(7:720,\ 8:1605,\ 9:6\) | 0 | 0 |
| \(\{0,1,4\}\) | \(7:908,\ 8:1915\) | 0 | 0 |
| \(\{0,1,2,3\}\) | \(9:5\) | 0 | 0 |
| \(\{0,1,4,5\}\) | \(9:10\) | 0 | 0 |
| \(\{0,1,2,5,14\}\) | \(9:1\) | 1 | 0 |
| Each of the other 9 four-point and 24 five-point axis classes | none | 0 | 0 |

The combined budget works because distinct planes through the axis share only the axial direction. For each axis set, I enumerated the attainable counts of nonaxial planar directions through eight, then minimized their sum over partitions of the remaining points among the other planes. Unenumerated counts were charged only nine, a conservative lower bound. The maximum possible nonaxial count in the richest plane was respectively \(8,7,6\) for \(k=3,4,5\).

**Exact check of the sole surviving core.** In \(z=0\), its nine \(xy\)-coordinates are
\[
T=\{(0,0),(1,0),(2,0),(5,0),(14,0),(0,1),(14,4),(5,13),(2,16)\}.
\]
It determines six planar directions. Normalizing one outside point to \(e_3\) adds nine distinct directions, for 15 total. For every other \(Q\) with \(z\ne0\), I normalized every pair difference of \(T\cup\{e_3,Q\}\) by its last nonzero coordinate. The exact histogram, written as `directions: number of choices of Q`, was
`15: 3, 21: 32, 22: 96, 23: 204, 24: 664, 25: 3624`.

Only \((14,0,4),(5,0,13),(2,0,16)\) stay within budget. A completion needs **seven** more points beyond \(T\cup\{e_3\}\), but only **three** are individually eligible, even before counting their mutual directions.
