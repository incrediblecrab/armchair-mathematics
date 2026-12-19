REPORT:

No counterexample. The exact search closed all **30 distinct positive-gap residual grids** at \((15,6)\), with no timeouts. A perimeter reduction extends the finite computation to a proof of the three-chain hypothesis for **every \(D\ge0\)**. Consequently, for \(n=2d+3\), the exact maximum among Sperner families of VC-dimension at most \(d\) invariant under permutations within three blocks is \(\binom nd\). At \((15,6)\) this is **5,005**, attained by the full six-layer. The unrestricted conjecture remains unresolved.

**Exact base computation.** Write \(r_D\) for the number of grid profiles of rank \(D\). For each base grid, I enumerated all antichains of size \(k=r_D+1\). A probe \(p\) of size \(D+1\) counted as shattered exactly when, for every \(0\le t\le p\), some selected \(f\) satisfied \(t\le f\le t+a-p\) coordinatewise, where \(a\) is the capacity vector. Every one of the 178 antichains shattered at least two probe profiles.

| Capacities | \(k\) | Antichains | Minimum shattered probe profiles |
|---|---:|---:|---:|
| \((0,1,2)\) | 2 | 3 | 2 |
| \((0,2,3)\) | 3 | 4 | 3 |
| \((1,1,1)\) | 2 | 9 | 2 |
| \((1,1,3)\) | 4 | 6 | 4 |
| \((1,2,2)\) | 4 | 23 | 3 |
| \((1,3,3)\) | 6 | 43 | 4 |
| \((2,2,3)\) | 7 | 42 | 6 |
| \((3,3,3)\) | 11 | 48 | 10 |

**Why the bases suffice.** Sort the capacities as \(a\le b\le c\), with \(a+b+c=2D+3\). If \(c\ge D+3\), then \(a+b\le D\le c\). Every \((x,y)\) extends to exactly one rank-\(D\) profile, and an antichain contains at most one profile above each \((x,y)\). No oversized antichain exists.

Otherwise, if \(c\ge4\), then \(b\ge2\) and \(D\ge2\). At each fixed first coordinate \(x\), partition the perimeter of the \((y,z)\)-rectangle into two increasing chains:
\[
(0,0)\to(b,0)\to(b,c),\qquad
(0,1)\to(0,c)\to(b-1,c).
\]
Since \(b+c-a\) is odd and at least \(c\), it is at least five. Thus \(1\le D-x\le b+c-1\): each chain contains exactly one rank-\(D\) profile, and at most one member of any antichain. Removing the perimeter therefore preserves any strict excess over the reference rank. The interior translates to capacities \((a,b-2,c-2)\) with reference rank \(D-2\).

A shattered interior probe of size \(D-1\) lifts to one of size \(D+1\): in each reduced block, put one restored coordinate on the probe and one off it. Select exactly one of that pair to realize either desired trace on the added probe coordinate while restoring the original profile. Iteration reaches the projection case or one of the eight bases above.

Finally, in each binomial-weight box indexed by \(s\), the same lift uses \(s_i\) added probe coordinates and \(s_i\) spare coordinates in block \(i\). Thus a VC-\(d\) family contributes at most the residual rank-\((d-\sum_i s_i)\) count. If \(\sum_i s_i>d\), even one selected profile in that box would shatter a probe of size \(\sum_i s_i\). Summing the nonnegative box weights gives exactly the weight of the full \(d\)-layer, \(\binom nd\).
