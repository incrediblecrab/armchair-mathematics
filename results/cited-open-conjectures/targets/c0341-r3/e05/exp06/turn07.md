REPORT:
No counterexample. **Every eligible gluing tested admits a \((2k+1:k)\)-coloring.** The even-seam hypothesis is therefore dead for these pieces: no rational reweighting can turn any of them into a counterexample.

| Pieces and weights | Gluings of eligible odd girth | Best exact \(W/A\) | Target |
|---|---:|---:|---:|
| \(C_{12}\): sharp depths 2–5, unit weights | 290,160 of 290,160 | \(42/17=5/2-1/34\) | \(5/2\) |
| \(C_{16}\): 30-positive-vertex support × depth-8 sharp, seam weight two | 8,960 of 8,960 | \(88/38=7/3-1/57\) | \(7/3\) |
| \(C_{16}\): full reference × depth-8 sharp, original weights added | 7,728 of 8,064 | \(88/39\) | \(7/3\) |

These are exact independent-set ratios, not claims that \(\chi_f=W/A\). I maximized over all 322 or 2,207 independent seam masks after edge deletion. At \(k=2\), the smallest \(A-2(d_1+d_2)\) was \(-3\); a violation required \(-4\) or less. At \(k=3\), the support gluings had \(A=38,39,40\) with counts \(2{,}106,2{,}374,4{,}480\); a violation required \(A\le37\). The 336 ineligible full-reference gluings had odd girth 7. Forcing every full-reference seam vertex to weight two changed the total weight; the best ratio then was \(92/41\).

**Why twisting fails:** all 155 tested \(C_{12}\) sharp disks and all 28 openings of the chosen depth-8 sharp piece reduced, preserving rim-coloring extendibility, to the rim plus one diameter. Put \(M=2k+1\) and \(Q_j=\{j,j+2,\ldots,j+2(k-1)\}\pmod M\). Around the rim, advance \(j\) by \(+1\) on every edge except one, where it advances by \(-1\). This closes after \(2M+2\) steps. Across *every* diameter the index changes by \(+1\) or \(-1\bmod M\), so opposite vertices receive disjoint sets. Every sharp disk thus accepts this law under every twist. Exact coloring checks found extensions for all 16 defect positions in each of the ten support openings, and at least six positions in each of the nine full-reference openings. That shared integral law rules out fractional incompatibility here, without settling the conjecture in general.
