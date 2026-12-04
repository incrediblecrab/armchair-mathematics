REPORT:
**The Andrásfai hypothesis is ruled out at both parameter pairs.** The exact search found minimum longest blue alternating paths of **12** and **21** vertices, respectively. Neither graph can be a counterexample to Conjecture 4.22, even in an order outside the search.

| \(N\) | Target \(\ell\) | Orders tested | Shortest to longest observed maximum | Orders attaining minimum | Blue edges | Maximum edges if \(\mathrm{AP}_\ell\)-free |
|---:|---:|---:|---:|---:|---:|---:|
| 20 | 9 | 14,112 | 12–19 | 304 | 120 | 112 |
| 35 | 15 | 76,032 | 21–31 | 4 | 385 | 364 |

Both red graphs had **zero triangles**. For every enumerated order, the interval DP counted vertices and maximized only over starts from smaller to larger, as the paper’s definition requires. To rebuild an order attaining each minimum, concatenate three blocks, each listing its residue class modulo 3 in increasing order with wraparound. The blocks’ first residues, in order, are **\((3,1,2)\)** for \(N=20\) and **\((32,24,28)\)** for \(N=35\).

The blue edge counts rule out **all** other orders. In an \(\mathrm{AP}_\ell\)-free ordered graph, delete the edge from each vertex to its leftmost earlier neighbor, if one exists. This removes at most \(N-1\) edges and isolates the first vertex. No reversed \(\mathrm{AP}_{\ell-1}\) can survive: its first edge goes from its largest vertex to its smallest, so the deleted neighbor of its largest vertex lies strictly farther left and would extend it to an original \(\mathrm{AP}_\ell\). Reversing the remaining order and iterating down to \(\ell=2\) gives the bound \((\ell-2)N-\binom{\ell-1}{2}\). The two blue graphs exceed it by **8** and **21** edges. This eliminates the proposed constructions, not the conjecture.
