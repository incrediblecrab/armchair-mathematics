REPORT:

**No counterexample through length 18.** In affine \(A_3\) with \(J=\{s_1,s_3\}\), all 1,632 zero-defect starts \(x\) with positive defect somewhere in \([x,w]\) had a positive upward reflection neighbor in \(M_J\). In 56 of those cases, **no eligible cover detected** the positive defect; a noncover reflection edge was necessary.

Counts are cumulative over full-support tops with \(D_R(w)=J\). A *tagged* start has a positive forbidden edge along which the cross-block dihedral slice degree rises.

| Length bound | Tops | Comparable \((x,w)\) in \(M_J\) | Zero starts | Zero with positive witness | Tagged starts | Tagged with a different-slice detector for some tag | Failures |
|---|---:|---:|---:|---:|---:|---:|---:|
| 16 | 481 | 62,031 | 26,436 | 924 | 592 | 236 | 0 |
| 18 | 684 | 127,618 | 46,314 | 1,632 | 1,076 | 464 | 0 |

The proposed mechanism **does produce forbidden positive edges**, but it never hid every detector. All 1,472 forbidden positive edges at zero starts were tagged. Of these edges, 632 had eligible positive detectors only in their own slice, 744 had detectors both inside and outside it, and 96 had detectors **only in a different slice**.

**Explicit near miss.** Take \(w=s_0s_1s_0s_2s_3s_0s_1s_2s_3s_0s_1s_2s_3=[6,5,7,-8]\) and \(x=[2,1,4,3]\). Here \(|I_w|=360\) and \(d_w(x)=\ell(w)=13\). Swapping positions \(2,4\) gives the forbidden upward neighbor \(z=[2,3,4,1]\), with \(d_w(z)=14\). Its slice contains three vertices of the same length parity as \(x\) and two of opposite parity, so the slice degree rises from 2 to 3. The **complete** eligible upward list is:

| Neighbor \(y\) | \(\ell(y)\) | \(d_w(y)\) |
|---|---:|---:|
| \([3,1,4,2]\) | 3 | **14** |
| \([2,0,5,3]\) | 3 | 13 |
| \([5,-2,4,3]\) | 7 | 13 |
| \([2,1,7,0]\) | 7 | 13 |

The unique detector swaps positions \(1,4\), not \(2,4\). Degrees were computed in the full interval by single-letter deletions retaining nonreduced products, and independently recounted by parity in the six position-pair slices. Positive witnesses were propagated down all Bruhat covers before testing neighbor eligibility. The evidence favors the assertion in this family; it does not settle it beyond the tested range.
