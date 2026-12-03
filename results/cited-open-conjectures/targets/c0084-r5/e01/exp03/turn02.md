REPORT:

**No counterexample through length 18.** In affine \(A_3\) with \(J=\{s_1,s_3\}\), there were **48** pairs with \(q_w(x)=0\) for which positive upward neighbors realized both singleton masks. **All 48 also had a positive upward neighbor retaining both descents.** The singleton masks first appeared together at \(\ell(w)=13\); they never hid every eligible witness in the tested range.

The exhaustive scan covered 693 tops with \(\operatorname{Des}_R(w)=J\) and 127,645 pairs \(x\le w\) with \(x\in M_J\). Of the 46,339 pairs with \(q_w(x)=0\), exactly 1,632 had positive defect somewhere in \([x,w]\). **Every one of those 1,632 pairs had a positive eligible neighbor**, whether or not both singleton masks occurred. Across these pairs, positive upward neighbor counts by mask were \(48\) for \(\varnothing\), \(712\) for \(\{s_1\}\), \(712\) for \(\{s_3\}\), and \(2,976\) for \(J\).

**Example at the first length with both singleton masks.** Take \(w=(6,5,7,-8)\), of length \(13\), and \(x=(2,1,4,3)\), with \(d_w(x)=13\). The table includes every positive upward neighbor and every upward neighbor retaining \(J\). Degrees are in the full interval \([e,w]\).

| Upward neighbor \(y\) | \(\operatorname{Des}_R(y)\cap J\) | \(d_w(y)\) |
|---|---|---:|
| \((2,-1,4,5)\) | \(\{s_1\}\) | 14 |
| \((2,3,4,1)\) | \(\{s_3\}\) | 14 |
| \((-1,1,4,6)\) | \(\varnothing\) | 14 |
| \((3,1,4,2)\) | \(J\) | **14** |
| \((2,0,5,3)\) | \(J\) | 13 |
| \((2,1,7,0)\) | \(J\) | 13 |
| \((5,-2,4,3)\) | \(J\) | 13 |

In particular, \(t_{2,3}x=(3,1,4,2)\) is the unique positive eligible neighbor here, with defect \(14-13=1\).

For reproducibility, the length-18 ball contained 4,255 windows. Two windows were joined when two entries \((a,b)\) changed to \((b+4k,a-4k)\) for some integer \(k\), with the other entries fixed. This enumerates all reflection edges, not just covers. Each top’s lower interval was independently checked against the subwords of a reduced word. The result supports the assertion for these tops; it does not settle it beyond the bound.
