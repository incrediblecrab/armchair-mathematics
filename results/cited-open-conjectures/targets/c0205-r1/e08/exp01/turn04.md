REPORT:
**None of the three degree-three interfaces admits a completion with all 12 heavy arcs critical.** Every one of the 1,210,871 eligible forest/interface orbits has a heavy arc with no feasible sole-crossing cut. This rules out the proposed \(k=3,n=14,h=12\) family, not the general \(k\ge3\) case.

| Heavy-forest split | Overlap 0 orbits | Overlap 1 orbits | Overlap 2 orbits | Orbits supporting all 12 | Best individual support |
|---|---:|---:|---:|---:|---:|
| \(8+6\) | 107,600 | 214,950 | 55,075 | 0 | 11/12 |
| \(7+7\) | 237,236 | 473,228 | 122,782 | 0 | 10/12 |

The fragment-capacity bound eliminated 141 of 161 colored forest shapes. For each remaining shape, the computation enumerated all 372,554 ordered partitions \((L,S,R)\) with \(|S|=2\) and nonempty sides. A cut supported an arc only if its side sizes met the tree charge bounds, that arc was the sole heavy \(L\to R\) crossing, no interface arc crossed, and both loopless internal adjacency matrices passed the exact row/column-sum flow test with all \(L\to R\) entries forbidden.

The scores allow **different internal matrices for different arcs**. Even that relaxation never reached 12, so no orbit required joint cut selection or connectivity testing. Turn 3 is the self-contained replay: for each orbit, any missing arc in its computed support mask is a refutation. Support audit SHA-256: `cdf9e14af225ebad1d492ed81d173d33f02a2a97fa09eb32510c8be16d9edb1d`.
