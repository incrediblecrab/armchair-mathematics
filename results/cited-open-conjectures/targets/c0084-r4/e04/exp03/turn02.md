REPORT:
**No counterexample occurs in affine \(A_3\) for \(J=\{s_1,s_3\}\) and \(\ell(w)\le16\).** The proposed obstruction does occur: at the seed, eight zero-defect tops make both named reflections positive while each loses a different descent. But four of those tops have one positive eligible neighbor on another string, and the other four have two. The minimum is **one**, not zero.

The exhaustive search covered 3,025 windows, 624 eligible tops, and 78,714 comparable pairs \(x,w\in M_J\). Of the 36,529 pairs with \(q_w(x)=0\), exactly 924 had positive defect somewhere in \([x,w]\). Their counts by number of positive eligible upward neighbors were \(1:364,\ 2:472,\ 3:76,\ 4:12\). In 28 pairs, two positive neighbors on the same residue string retained opposite descents; 20 of these pairs had one positive eligible neighbor and eight had two.

**Sharp seed example.** Take \(x=[2,1,4,3]\) and \(w=[13,-2,0,-1]\), with reduced word `0302103210321` for \(w\). Here \(d_w(x)=\ell(w)=13\). Both \(xt_{1,3}=[4,1,2,3]\) and \(xt_{3,5}=[0,1,6,3]\) have degree 14; the first retains only \(s_1\), the second only \(s_3\). The complete list of eligible upward neighbors is:

| \(y\in M_J,\ x\to y\le w\) | \(\ell(y)\) | \(d_w(y)\) |
|---|---:|---:|
| \([2,0,5,3]\) | 3 | 13 |
| \([3,1,4,2]\) | 3 | 14 |
| \([2,1,7,0]\) | 7 | 13 |
| \([5,-2,4,3]\) | 7 | 13 |

Thus \(xt_{1,4}=[3,1,4,2]\) is the unique eligible detector. Degrees were counted in the full subword ideal before filtering by descents, using all single-letter deletions of a reduced word, including nonreduced products. The downward neighbors were independently checked against affine inversions. The evidence favors the assertion in this parabolic; it does not settle larger lengths.
