REPORT:

No counterexample through length 18. In the braid-split group \((m_{01},m_{02},m_{12})=(6,3,6)\), all **98,989** common tops of \(z_+=10210212\) and \(z_-=21201201\) had \(q_w(10201)\ge 6\). Exactly 24 attained 6. Whenever either marked vertex had positive defect, the source defect was at least 7. Thus no common top reached the zero-source condition for testing the rest of \([x,w]\).

The intended nonadjacency does hold. Positions \(1,2,3,5,7\) give \(x\le z_+\), and inversion gives \(x\le z_-\). The only single-letter deletions reducing to length 5 gave `12012`, `10210` at \(z_+\) and `01201`, `21021` at \(z_-\). None equals \(x\); every other deletion had length 7.

I enumerated group elements by length, propagated common-top membership along Bruhat covers, and counted reflection neighbors using **all** single-letter deletion products, including nonreduced ones. Direct subword enumeration of \(I_w\) gave these representative degree checks:

| Reduced top \(w\) | \(\ell(w)\) | \(\lvert I_w\rvert\) | \(d_w(x)\) | \(d_w(z_+)\) | \(d_w(z_-)\) |
|---|---:|---:|---:|---:|---:|
| `21020102012` | 11 | 240 | 17 | 11 | 11 |
| `212010210212` | 12 | 384 | 19 | 13 | 12 |
| `212101020101212` | 15 | 688 | 22 | 17 | 17 |

The length-15 example recovers **both** distant positives, each of defect 2, but \(x\) already has defect 7. The proposed mechanism is therefore excluded through the stated bound; this does not settle the general assertion.
