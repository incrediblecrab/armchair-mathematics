REPORT:
**No counterexample.** In affine \(G_2\), at arbitrary top length, every corank-seven zero-defect point \(x\) covered by one of the marked corank-six points \(y\) has **two or four** positive-defect upward reflection neighbors. This rules out the tested hypothesis, not the general lookup statement.

| Positive neighbors of \(x\) | Distinct refined \((w\text{-region},x)\) with \(q_w(x)=0\) |
|---:|---:|
| 0 | 0 |
| 2 | 371 |
| 4 | 1,005 |
| **Total** | **1,376** |

The computation regenerated all **1,267** marked corank-six classes. Refining to depth seven gave 1,523 marked points across 351 top regions, with 8,921 lower-cover incidences and 6,859 distinct starts. For each start, the affine-reflection test on \(vx^{-1}\) included **every** \(v\le w\) at coranks \(6,4,2,0\), not just \(v\ge y\). Exactly 1,376 starts had seven upward neighbors, equivalently \(q_w(x)=7-7=0\). In **25** of these, every cover was regular: both detectors were at corank four, three ranks above \(x\).

The unbounded regions were handled by solving the integer reflection and length-drop equations, not by extrapolating samples. Drops \(1,3,5,7\) gave respectively 1,189, 1,547, 2,213, and 2,424 rule boxes. Propagating their guards gave 11,732 depth-seven top regions; on every region with a marked point, the rule-generated stars agreed with the direct reflection tests.
