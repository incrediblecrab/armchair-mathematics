REPORT:

No counterexample in the prescribed affine \(A_5\) search. Of **95,950** start–top pairs passing all four slice tests, **95,918** already had \(q_w(x)>0\). The other **32** had \(q_w(x)=0\), but **each had exactly two positive upward reflection neighbors in \(M_J\)** outside the forced slice.

The search covered 80 admissible starts of minimal-coset length at most 7 and 10,058 maximal tops of minimal-coset length at most 20; 4,422 distinct tops survived the slice tests. The first 48 distinct surviving tops gave 232 pairs, none neutral. All 32 neutral pairs occurred at the top-length bound \(\ell(w)=26\), with two tops for each of 16 starts. For the proposed seed \([3,2,1,6,5,4]\), the minimum defect over its 2,374 surviving tops was 6.

An explicit neutral case is \(x=[4,3,-1,7,6,2]\), \(w=[-1,-2,-3,26,1,0]\). Here \(xrs,xsr\le w\) while \(xrsr,xsrs\not\le w\). The unrestricted degrees are \(d_w(x)=26\) and \(d_w(xr)=d_w(xs)=27\). Both forced witnesses are nonmaximal, but two maximal covers detect the defect. The **complete** list of upward maximal neighbors is:

| Neighbor \(y\) | \(\ell(y)\) | \(d_w(y)\) |
|---|---:|---:|
| \([5,3,-2,7,6,2]\) | 11 | 26 |
| \([6,3,-1,7,4,2]\) | 11 | 27 |
| \([4,1,-1,9,6,2]\) | 11 | 27 |
| \([4,3,-1,8,6,1]\) | 11 | 26 |

Degrees counted every affine transposition of length at most \(2\ell(w)\), using affine rank counts for Bruhat membership. Maximality was tested on the actual neighbor, not its coset lift. The slice construction therefore **does force the intended witnesses at neutral starts**, but never hides the defect from all maximal neighbors in this range. That supports the assertion here, not a general proof.
