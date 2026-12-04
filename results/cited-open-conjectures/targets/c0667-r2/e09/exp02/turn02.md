REPORT:
No counterexample. Of 4,136 feasible parameter tuples at orders 31–37, exactly 3,117 passed the strict sector test: both leading eigenvalues were symmetric under exchange of the short arms. **Every retained tree had a gap more than 3,142 times the minimum balanced-double-comet gap at its order.**

The unique smallest ratio occurred at \((n,a,b,t,k,s)=(31,3,3,13,4,1)\). From one junction, grow two paths of 3 edges and one of 13 edges. Attach 3 leaves to each short-path hub, 4 to the long-path hub, and 1 to the junction. The best order-31 comet was \(C(6,19)\).

**Exact certificate.** Set \(D=2^{48}\). In the table, \(p_i<D\lambda_i<p_i+2\). The brackets were certified by integer sign counts of the leading principal minors of the scaled orbit quotient.

| Tree | \(p_1\) | \(p_2\) | Strict interval for \(Dg\) |
|---|---:|---:|---:|
| Three-arm tree | 650048768670021 | 649271122999215 | \((777645670804,\ 777645670808)\) |
| \(C(6,19)\) | 755276742012205 | 755276494523161 | \((247489042,\ 247489046)\) |

The largest odd eigenvalue satisfied \(D r_B<583867285852401<p_2\) for the three-arm tree, so its second quotient root is indeed \(\lambda_2\). Every other legal order-31 comet had \(Dg>332575084\). Thus the winning ratio lies strictly between \(388822835402/123744523\) and \(388822835404/123744521\); every other retained tuple had ratio greater than \(270424614064/55340233>4886\).

The symmetric-sector crossing occurs at every tested order, but it does not produce a competitive gap anywhere in this grid. This rules out the tested hypothesis, not a counterexample elsewhere.
