REPORT:

No counterexample. Across all five single-bond changes, **none of the 66,660 maximal zero-defect starts had a positive-defect witness anywhere above it**. The proposed mechanism fails for all 12 seed tops: every comparable maximal lift of one of the 56 original seed pairs already had positive defect at the start.

For the prescribed length-16 top, each change gave exactly one maximal top lift and one comparable maximal start lift. The table gives full-interval degrees, not quotient degrees.

| Bond changed to \(\infty\) | \(\lvert I_w\rvert\) | \(d_w(x)\) | \(q_w(x)\) |
|---|---:|---:|---:|
| \(01\) | 2,552 | 25 | 9 |
| \(12\) | 2,364 | 27 | 11 |
| \(23\) | 2,604 | 30 | 14 |
| \(03\) | 2,672 | 27 | 11 |
| \(02\) | 4,764 | 32 | 16 |

In generator notation, the lifted top is `1032103210321031` in every row. The start is `231031` for bond \(03\) and `210301` otherwise. In every row, at least one lift of the original detector also remained an eligible positive upward neighbor.

Across all seeds, each cycle-bond change retained 20 of 41 top lifts and gave 9,434 zero starts among 20,700 maximal pairs. Changing \(02\) retained 28 of 76 and gave 28,924 zero starts among 61,128 pairs. I built each full lower interval by subwords, counted reflection edges by single-letter deletion **including nonreduced products**, and propagated witnesses downward from every positive vertex without a maximality filter. An independent integer root-matrix computation confirmed positive start defect for all 596 comparable maximal seed-lift pairs. This exhausts the specified experiment, not the general assertion.
