REPORT:

**Distances \(5,6,7,8\) are excluded** for a putative counterexample at \(k=6,\ n=s+16\), under the logged reductions \(e(F)\ge106\) and \(\Delta(F)\le12\), where \(F=\overline G\). No counterexample was found. The proposed chain works, and distance 8 needs no special choice of repair edge.

| Distance | Exact computation | Consequence |
|---|---|---|
| 5 | Of 64,800 placements of nonempty sets of surviving \(I\)-vertices in the six path slots, none met the required neighbor counts. | Every repair outside \(I\) omits \(I\), so \(G-I\) is saturated. But \(e(F-I)\ge46\), above the established maximum 45 at \(n-s=11\). |
| 6 | Zero of 1,044 placements passed the same test. | Deletion gives \(e(F-I)\ge58\), above the established maximum 55 at \(n-s=12\). |
| 7 | Up to block reversal, only \((p,q,u,c)=(1,3,0,0),(1,4,1,0),(1,5,2,0)\) passed the six-active-vertex bound. | Each repair omission is at distance 6 from an anchor, already excluded. |
| 8 | Excluding distances 5 and 6 leaves \((1,5,0,0),(2,5,0,1),(4,4,2,0),(5,5,0,4)\). Their lower bounds on active **block** vertices are \(5,7,8,10\), respectively. | Only \((1,5,0,0)\) fits six slots. Its anchor distances are 7 and 3, so the distance-7 result excludes it. |

The distance-8 simplification comes from repairing **any** cross edge whose row and column are full; at most four holes guarantee one exists. After repair, every surviving nonendpoint still sees the opposite marked endpoint in \(F\), and a marked endpoint stays active unless its opposite block is a singleton. This gives the bound \(p+q-\mathbf1_{p=1}-\mathbf1_{q=1}\) without charging any slack for isolates.

This verifies the hypothesis, not equality for the whole \(n=s+16\) slice or the general conjecture.
