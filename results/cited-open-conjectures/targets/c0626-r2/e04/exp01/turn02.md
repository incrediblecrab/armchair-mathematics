REPORT:

**No counterexample occurs in the tested family.** At length 22, the minimum indexed \(N_{12}\) is **348** for monochromatic triples, **1,150** for one triple with offsets \((0,0,1)\), and **5,124** for one triple with offsets \((0,1,2)\). Both splits raise the minimum.

The exact Eisenstein-integer transform covered all 210 placements of six triples and, for each split pattern, all \(210\cdot6=1,260\) marked placements. Dihedral symmetry reduced these to 26 unmarked and 132 marked cases. Fixing the last base label to zero covered all \(3^{10}\) labelings per placement up to translation, since translating 12 terms does not change their ternary sum.

| Triple pattern | Tripled sites | Split site | Base labels, sites 0–9 | Independent DP counts at binary sum zero, ternary sums \(0,1,2\) |
|---|---|---:|---|---:|
| Monochromatic | 0,1,2,3,4,5 | — | `0001000110` | (348, 7556, 12272) |
| \((0,0,1)\) | 0,1,2,3,5,6 | 0 | `1111011100` | (1150, 10257, 9041) |
| \((0,1,2)\) | 0,1,2,3,8,9 | 1 | `0000111100` | (5124, 5915, 9053) |

Each row reconstructs a minimizer: site \(i\) is \(e_i\) and site \(5+i\) is \(e_i+e_{(i+1)\bmod5}\) for \(0\le i<5\). Unlisted sites occur once; offsets are added modulo 3 only at the marked site. The first DP entry independently confirms the indexed \(N_{12}\) at each minimum. This rules out the proposed construction, not a counterexample on unrestricted sequences.
