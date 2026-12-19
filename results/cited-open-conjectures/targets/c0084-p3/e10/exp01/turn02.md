REPORT:

No counterexample. The proposed extension **can erase the sole long detector while leaving \(x\) at zero and a positive witness above it**: this happened in 44 extension triples. In every one, an eligible neighbor already in the old interval changed from zero to positive. None relied solely on a newly admitted neighbor.

All 56 noncover-only seeds had **exactly one** eligible positive endpoint, and none supported an outside-slice-only edge. Their top lengths were 16, 17, and 18, with 24, 16, and 16 seeds respectively. Thus none of the 96 previously counted outside-slice-only edges belonged to these seeds.

**Shortest seed**, minimizing \(\ell(w)\) then \(\ell(x)\): in affine \(A_3\) with \(J=\{1,3\}\), take \(w=[-3,-4,18,-1]\) and \(x=[1,-2,7,4]\). Here \(|I_w|=660\), \(\ell(x)=6\), and \(d_w(x)=\ell(w)=16\). The complete eligible upward list is:

| Left reflection | Endpoint \(tx\) | Length gain | \(d_w(tx)\) |
|---|---|---:|---:|
| \(t_{4,5}\) | \([0,-2,7,5]\) | 1 | 16 |
| \(t_{3,4}\) | \([1,-2,8,3]\) | 1 | 16 |
| \(t_{1,2}\) | \([2,-3,7,4]\) | 1 | 16 |
| \(t_{1,4}\) | \([4,-2,7,1]\) | 1 | 16 |
| \(t_{3,5}\) | \([-1,-2,9,4]\) | **3** | **17** |
| \(t_{4,6}\) | \([1,-4,7,6]\) | 3 | 16 |
| \(t_{3,8}\) | \([1,-2,12,-1]\) | 5 | 16 |

There is also a positive **ineligible** cover: \(t_{1,7}x=[7,-2,1,4]\) has length 7 and degree 17. This pair refutes a cover-only test, not the stated assertion.

**Extension test.** Enumerating by Bruhat order gave 340 distinct tops \(w'\in M_J\) of lengths 19–22 and 3,288 triples \((w,x,w')\) with length gain at most four. The start remained zero in 292 triples. The old detector survived in 56; it vanished in the other 236. Of those 236, the full interval \([x,w']\) had **no** positive witness in 192 and had a replacement detector in all remaining 44. After deduplication, all 76 distinct decisive \((x,w')\) pairs had a detector. Degrees were counted in the full lower interval using all reflection edges, and witnesses were searched without the \(M_J\) restriction.

For an explicit replacement, keep \(w=[-3,-4,18,-1]\) but take \(x=[4,-3,6,3]\) and \(w'=[-4,-5,21,-2]\). The top length and \(d(x)\) both rise from 16 to 19. The sole old detector \(t_{4,7}x=[7,-3,6,0]\) gains only two neighbors: its degree rises from 17 to 19, so its defect vanishes exactly as predicted. But the eligible cover \(t_{2,4}x=[2,-3,8,3]\) rises from degree 16 to 20. The erasure mechanism is real; as a route to a counterexample, it fails throughout the tested range.
