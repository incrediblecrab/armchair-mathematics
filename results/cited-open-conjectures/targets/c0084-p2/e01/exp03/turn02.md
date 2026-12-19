REPORT:

**No counterexample through \(\ell(w)=16\).** In affine \(A_3\) with \(J=\{s_1,s_3\}\), I checked all 624 maximal-representative tops and all 78,714 pairs \(x\le w\) in \(M_J\). Exactly 924 pairs had \(d_w(x)=\ell(w)\) and positive defect somewhere above \(x\); **all 924 had a positive-defect upward reflection neighbor in \(M_J\)**. The first such pairs occurred at \(\ell(w)=10\).

The proposed obstruction did occur: 426 of the 924 pairs had two intrinsic maxima in \(xH\cap I_w\). In 16 pairs, there was a positive upward neighbor in that slice but **none** of its positive upward neighbors retained both right descents. In every one of those 16 cases, a neighbor outside the slice detected the defect.

For an explicit near miss, take the affine windows \(w=(13,-2,0,-1)\) and \(x=(2,1,4,3)\), with reduced words `0302103210321` and `13`. Here \(|I_w|=360\) and \(d_w(x)=\ell(w)=13\). The slice has two intrinsic maxima, \((6,1,0,3)\) and \((-2,1,8,3)\). Its two positive upward neighbors of \(x\), \((0,1,6,3)\) and \((4,1,2,3)\), each have degree 14 but each loses a right descent. The **complete** list of upward neighbors of \(x\) in \(I_w\cap M_J\) is:

| \(y\) | \(d_w(y)\) |
|---|---:|
| \((2,0,5,3)\) | 13 |
| \((3,1,4,2)=s_2x\) | **14** |
| \((2,1,7,0)\) | 13 |
| \((5,-2,4,3)\) | 13 |

I built each full \(I_w\) by subwords and counted reflection edges by deleting each position of one reduced word for every vertex, retaining nonreduced deletion products. Thus the degrees include noncovers and use no affine-reflection cutoff. The two-maxima mechanism produces genuine degree rises, but the bounded evidence favors the statement, not a counterexample; it does not settle larger lengths.
