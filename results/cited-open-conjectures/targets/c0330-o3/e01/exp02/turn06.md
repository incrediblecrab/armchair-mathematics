REPORT:

No counterexample was found. The search rules out the entire subfamily in which the \(s\)-clique is fully joined to the matching, and it rules out \(h=3\) even with defective spokes. **The unresolved case is \(h=5\) with \(2\le t\le6\)**, or \(m=n-s\in\{9,11,13,15,17\}\).

The exact copy test used \(F=\overline G\): \(G\) contains \(K_s\vee P_4\) iff deleting \(m-4\) vertices from \(F\) leaves a subgraph of \(P_4\cup sK_1\), since \(\overline{P_4}\cong P_4\). Saturation requires this test to fail for \(F\) but pass for every \(F-e\), \(e\in E(F)\). Removing a universal vertex preserves \(m\) and the deficit below the conjectured bound; the supplied \(s=3\) theorem gives the base case.

For \(m=5,7\), the maximum complement sizes of saturated hosts were **6 and 16**, respectively; strict counterexamples require at least 7 and 17. Both maxima are attained by \(K_s\vee(K_3\cup\frac{m-3}{2}K_2)\). For \(m=7\), the remaining maximum-degree-five complement search produced 29,373 descriptions after filtering: 29,224 had a forbidden-copy-free host, but none passed every edge deletion.

For fully joined \(h=5\), the preliminary filters left 50,870 profiles at \(t=2\), two at \(t=3\), and none at larger \(t\). No profile at \(t=2,3\) survived the degree and witness tests.

With defective spokes, the search used a separate restriction: after adding an edge between two matching pairs, a witness can use **at most one vertex from all other pairs combined**. Two would force a \(C_4\) in the retained complement. For \(h=5\), 1,129 exceptional-graph and defect-count profiles survived the necessary tests. Grouped by their computed **upper bound** on \(t\), the counts were \(2:822,\ 3:212,\ 4:77,\ 5:16,\ 6:2\). These are not saturated graphs: their individual spoke-incidence patterns were not exhausted. The evidence favors the conjecture within this family but does not settle that last branch.
