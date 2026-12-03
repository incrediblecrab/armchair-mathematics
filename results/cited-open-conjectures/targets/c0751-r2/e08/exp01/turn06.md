REPORT:

**Every ten-point set in \(\mathbb R^3\) has an odd plane direction.** The two sweeps admit combinatorial candidates, but none has a realizable planar quotient. Together with the supplied smaller-size exclusions, this raises the minimum possible counterexample size to **12**. The unrestricted question remains open.

The exact sweep counts were:

| Anchor | Ordered fiber-size lists | Lists surviving both sweeps | Compatible outer paths, summed over lists |
|---|---:|---:|---:|
| Six sites | 126 | 0 | 0 |
| Eight sites, two double fibers | 28 | 22 | 4,416 |
| Eight sites, one triple fiber | 8 | 2 | 1,032 |

The split is exhaustive: a secant in a ten-point all-even set must occupy six or eight parallel lines. The six-site branch failed for every fiber order. In the remaining branch, every secant direction accounts for either two disjoint pairs or the three pairs on a triple. Since \(\binom{10}{2}=45\) is odd, **some direction contains a triple**. Reanchoring there covers the two-double cases as well.

The triple site survived only in the two middle positions of the initial quotient order, which are equivalent by reversal. At one position, the 516 surviving paths gave 172 labeled incidence patterns and **17 types up to relabeling**. In every type, the other seven sites lay on three lines through the triple site, distributed \(3,2,2\).

For the exact realization check, I placed the triple site at the origin and wrote the other sites as \(t_i v_i\), with the three arm vectors normalized to \((1,0),(0,1),(1,1)\) and one radius normalized to \(1\). Each outer event imposed zero determinants on its parallel chords. Computing over \(\mathbb Q\) and cancelling only factors required to be nonzero—radii and same-arm radius differences—gave the contradiction **\(1=0\) for all 17 types**. No height equations or order inequalities were needed: every candidate already failed in the quotient.
