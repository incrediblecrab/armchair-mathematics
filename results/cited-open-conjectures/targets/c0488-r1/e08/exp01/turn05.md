REPORT:

No counterexample was found. The product and linear-form layer tests leave **2,004 numerical candidates** of length 125 with tail at least 7. The nonexistence hypothesis remains open: the tests narrow the construction search but do not rule out the slice.

| Necessary conditions imposed | Vectors remaining |
|---|---:|
| Paired strict Macaulay growth after the linear and quadratic length bounds | 45,369 |
| Recursive complete-intersection bounds | 11,830 |
| Audited smaller-variable constraints | 11,827 |
| Product tests on both sides | 9,817 |
| Nested four-variable layers on the residual side | 5,594 |
| Nested four-variable layers also on the linked side | **2,004** |

For tail sums \(7,8,9,10,11\), the respective survivor counts are \(799,600,322,205,78\); none survive with tail \(\ge12\). Every survivor has \(a_2=15\), so **a realizable residual quotient would have no quadratic relation**. Its link has degree-two value 14 in 270 cases and 15 in the other 1,734. The layer test used componentwise nesting and the audited four-variable constraints, not a maximal-rank assumption.

One surviving **construction target**, with its link computed as \(b_i=[z^i](1+z+z^2)^5-a_{10-i}\), is
\[
a=(1,5,15,25,29,27,16,6,1,0,0),\qquad
b=(1,5,14,24,29,24,16,5,0,0,0).
\]
Here \(\sum a_i=125\), \(a_7+a_8=7\), \(\sum b_i=118\), and \(\sum_{i=0}^3 b_i=44\). If \(b\) came from the required reduced point set in a five-cubic complete intersection, it would therefore give \(56-44=12\) independent cubics. The numerical layer witnesses do **not** establish such a realization.

The positive control passed on both sides: its residual vector is \((1,5,14,25,31,27,16,6,1,0,0)\), of length 126 and tail 7, leaving \(243-126=117\) grid points. Direct descending lexicographic enumeration gives \(\omega'_8=(1,1,1,0,0,0)\) and \(H'_8=81+27+9=117\). Thus the control attains the prediction; no certified object exceeds it.
