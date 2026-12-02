REPORT:
The rounding-surplus hypothesis is **ruled out for both tilings**. In \(\mathbb Z_{1024}\), the exact maximum size of a 3-cube-free union of exactly \(5q\) cells is **640** for both \(q=7\) and \(q=11\).

| \(q\) | Cells selected | Requirement to reach 641 points | Actual-cube cuts | SAT result |
|---:|---:|---|---:|---|
| 7 | 35 | At least 11 cells of size 19 | 17,160 | UNSAT |
| 11 | 55 | At least 36 cells of size 12 | 78,562 | UNSAT |

Each cut forbids selecting all cells touched by the seven nonempty subset sums of an actual residue triple, computed modulo 1024 with repetitions allowed. These cuts already made both instances UNSAT; completeness of the cube list was not needed.

The bound is attained in both tilings by selecting residues \(\{1,3,4,5,7\}\bmod 8\) in every sector. The exact count was **640 points and zero ordered cubes**. Thus neither tiling supplies a counterexample; the unrestricted conjecture remains unresolved.
