REPORT:

**No counterexample.** At \(k=3\), every tested tetrahedral assembly of odd girth at least 9 has a corner mask attaining all four local maxima. The proposed one-unit loss occurs, but only when the identifications create a short odd cycle.

Exact enumeration gave 28 oriented port tables for the reference piece and 27 normalized tables for the sharp pieces at depths 2–8. Testing all 16 corner masks for each of the \(28^2 27^2=571{,}536\) ordered table quadruples gave **570,914 with no loss and 622 with loss exactly one**.

All 622 conflicts fail the odd-girth test. Replacing each port-pair parity distance by its maximum over realizations of the same maximum-mask relation gives a conservative upper bound on the shortest odd closed walk. Those bounds were 3 for 276 conflicts, 5 for 338, and 7 for the remaining 8. This exclusion held even without requiring cofacial ports. The recursive relation-and-distance calculation stabilized at subtree height four, so allowing arbitrary sharp-family expansion sites and depths did not rescue a conflict.

For the tested cofacial realizations, the obstruction was stronger: 414 conflict quadruples forced a triangle, and the other 208 could attain odd girth 5 but no higher. One planar near miss had \(W=92\), \(A=39\), and \(3W-7A=3\), but odd girth 5.

Thus at eligible odd girth, sharp depths \(d,e\) give exactly \(W=64+7(d+e)\) and \(A=28+3(d+e)\), so **\(3W-7A=-4\)**. The best eligible ratio in the requested range was attained at \(d=e=8\): \(176/76=44/19=7/3-1/57\). This rules out the tetrahedral certificate with the prescribed weights, not a counterexample to the conjecture by other means.
