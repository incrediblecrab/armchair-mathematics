REPORT:

**All 1,176 even–odd pairs have unequal stable principal specializations.** Evaluation at \(q=3\) modulo \(998244353\) separated every pair; \(q=9\) also separated every pair. No tie required a symbolic cleared-difference calculation. The parity-cancellation hypothesis is ruled out for the specified parameters, not for untested parameters. Conjecture 2.11 remains open.

| \(d\) | Arm lengths \(L\) | Pairs tested, in increasing \(L\) | Products of \(P_{\rm even}(3)-P_{\rm odd}(3)\) modulo \(998244353\), by \(L\) |
|---|---|---|---|
| 3 | 6–9 | 8, 32, 80, 160 | 204742974, 153383503, 483736339, 804579366 |
| 4 | 7–10 | 16, 80, 240, 560 | 205279243, 557940376, 555432858, 190004894 |

Here \(P_T=\operatorname{ps}(X_T)\). Conditioning on root color \(c\), with \(z=q^c\), gives \(F_T(z)=z\prod_U(P_U-F_U(z))\) over child branches \(U\). Summing over all \(c\ge0\) sends each \(z^k\) to \(1/(1-q^k)\). Every denominator was invertible at both evaluation points through the maximum tree order, 113. Thus each nonzero product certifies that **every** difference in its group is nonzero, without truncating the color palette.

For example, \(d=3,\ L=6,\ (s_1,s_2,s_3)=(1,2,3)\), and \((r_1,r_2,r_3)=(1,1,1)\) give two 31-vertex trees. Their residues at \(q=3\) are **807399308** (even) and **382671839** (odd). As throughout the search, deleting the unique hub of degree above three leaves an undecorated arm of order \(L\) in the even tree, but no component of that order in the odd tree. Erasing a site hides the parity distinction; with all sites present, it survives the stable specialization in every tested pair.
