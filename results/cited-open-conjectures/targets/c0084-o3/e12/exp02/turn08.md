REPORT:

No counterexample. **Not one tested pair \(x\le w\) had \(q_w(x)=0\) and a positive-defect vertex above \(x\).** Thus the lift-and-cut hypothesis failed before the neighbor condition became decisive: cuts could restore zero defect at the base, but none did so while retaining positivity above it.

| Seed | Bonds \((m_{01},m_{02},m_{12})\) | Distinct tops at cut depths \(0,1,2\) | Base–top pairs tested | Base scope |
|---|---|---:|---:|---|
| Length 25 | \((2,6,6)\) | 1, 6, 20 | 105,718 | Full intervals |
| Length 25 | \((2,\infty,6)\) | 1, 6, 20 | 113,280 | Full intervals |
| Length 25 | \((6,3,6)\) | 16, 128, 508 | 10,430,200 | Full intervals |
| Length 46 | \((2,6,6)\) | 1, 11, 64 | 122,531,418 | Full intervals |
| Length 46 | \((2,\infty,6)\) | 1, 11, 64 | 158,610,986 | Full intervals |
| Length 46, unchanged word | \((6,3,6)\) | 1, 19, 180 | 159,549,021 | Every base of length \(\ge36\) |
| Length 46, all lifts | \((6,3,6)\) | 512, 7,424, 36,608 | 64,413,440 | Every base at or above a length-preserving lift of \(x_0\) |

The last two rows overlap. For the unchanged length-46 parent, 33 seed-base lifts lay below it: 29 had defect zero, one had defect 1, and three had defect 3. Depth-one cuts repaired a positive base to zero in **12** cut–base pairs; depth-two cuts did so in **102**. Every repaired interval was regular above its base. Across all 512 lifted parents and their cuts, 425,760 of the 464,704 seed-base pairs had zero defect, and every one was regular above.

The degree calculation used \(J=\varnothing\) and exact integer reflection actions in each target group, including the infinite-bond group itself. Reversing every single-letter deletion of a reduced word, **including nonreduced deletion products**, gave all upward neighbors; their count plus \(\ell(x)\) gave \(d_w(x)\). A separate propagation along covers tested whether any positive vertex lay above \(x\). As a control, the affine length-46 seed recovered six cover neighbors of degree 46 and four rise-three neighbors of degrees \(46,46,47,47\).

These computations favor the assertion on the tested families; they do not prove it in general.
