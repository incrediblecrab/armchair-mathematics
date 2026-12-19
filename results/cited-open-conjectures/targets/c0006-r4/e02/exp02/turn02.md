REPORT:

**No counterexample.** At both conjectured values, the minimum longest blue alternating path was exactly \(\ell\), one vertex above the avoidance threshold. This rules out every positive clique-size vector and internal cut for the two supplied masks, but not other colourings.

| \((k,\ell,N)\) | Size vectors | Vector–cut pairs | Minimum longest blue AP | Pairs attaining minimum |
|---|---:|---:|---:|---:|
| \((5,7,27)\) | 65,780 | 328,900 | 7 | 421 |
| \((4,9,28)\) | 17,550 | 70,200 | 9 | 28 |

The interval DP counted only paths starting left-to-right, as in the paper. A longer path also contains the target as a traversal prefix. No red monotone cycle can use two vertices of one clique: two would be consecutive in the selected circular order, possibly across the closing edge, and their edge is blue. A red cycle would therefore project to one in the base mask, where direct enumeration found none.

Independent enumeration of increasing tuples gave these checks on two minimizers. Clique labels are 1-based; unlisted sizes are 1. Each cut is after the indicated position in the unrotated expansion.

| Base | Nonunit clique sizes | Cut after position | Red \(\mathrm{MC}_k\) / tuples | Blue \(\mathrm{AP}_\ell\) / tuples |
|---|---|---:|---:|---:|
| 22-vertex mask | \(s_1=3,\ s_{12}=s_{13}=s_{17}=2\) | 1 | 0 / 80,730 | 63 / 888,030 |
| 24-vertex mask | \(s_{12}=3,\ s_{19}=s_{24}=2\) | 27 | 0 / 20,475 | 17 / 6,906,900 |
