REPORT:

**No counterexample exists at slack \(n-p-q=8\).** The coefficient filter and exact cap-table searches establish that a product attains the maximum throughout this slack. This rules out the tested route to a counterexample, not a counterexample at larger slack.

At anchor \((1,1)\), the verified Newton coefficient bounds, grouped by total degree and ordered by increasing \(j\), were
\[
(256),\qquad (130,130),\qquad (46,36,46),\qquad (10,8,8,10).
\]
I independently enumerated the lower-slack maxima used at the other anchors: at slacks \(2,4,6\), respectively, there were \(4,49,18{,}225\) ordered prefix/suffix clique pairs. Their maxima agreed with the exact product maximum for every \(1\le q\le p\le45\), covering every anchor needed.

Of the **293,761** pairs \(1\le q\le p\le766\), the initial coefficient bound left **486** possible strict gains. Propagating the forward-difference bounds from other integer anchors reduced that to **211**. I computed the exact unsaturated maximum at all 211; **none even tied the product**. In each search, a feasible table attained the upper bound at the root: nonnegative integer clique prices, with any uncovered vertex weight paid by singleton prices, certified the bound without relying on floating-point optimality.

Every one of those 211 maxima was attained by taking a product and trimming its single saturated trace to make it unsaturated. The closest case was \((n,p,q)=(13,3,2)\): the exact unsaturated maximum was **647**, while the nine product splits, in order of increasing first-block size, scored
\[
386,\ 372,\ 558,\ 528,\ 638,\ 580,\ \mathbf{650},\ 520,\ 562.
\]
Thus even the closest candidate fell short by three sets.

The remaining cases at this slack are covered: a saturated trace forces the table inside a product, complementation covers \(q>p\), and for \(p\ge767\) the four-hole product strictly beats the unsaturated bound \(32(p+1)^3\).
