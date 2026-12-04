REPORT:

**Conjecture 4.7 holds at \((4,10)\): \(R_{\mathrm{ref}}(P_4^{\mathrm{alt}},C_{10}^{\mathrm{mon}})=28=\lfloor3(10-\tfrac12)\rfloor\).** An independently checked unrestricted UNSAT proof rules out every 28-vertex counterexample, not just the sampled rank words.

**Lower bound.** On vertices \(0,\ldots,26\), color \(ij\) red exactly when \(\lfloor i/3\rfloor=\lfloor j/3\rfloor\). The exact counts were zero forward and zero reflected red traversals on 17,550 four-sets, and zero blue perimeters on 8,436,285 ten-sets. Each red component has only three vertices, and any ten sorted vertices include two consecutive selections from the same triple.

**Upper bound.** All 378 edge colors on \(K_{28}\) were free. On each \(i<j<k<l\), the encoding forbade both red triples \(\{il,jk,jl\}\) and \(\{il,jk,ik\}\). For blue, it required the closing edge of every increasing path of exactly nine edges to be red, without restricting chords. The resulting CNF had 1,708 variables and 51,590 clauses. The checker independently regenerated all clauses and verified 30,551 reverse-unit-propagation additions through the empty clause. Proof SHA-256: `e272132244e2f624ec3a880ef8635d6ba8eb5a5db1fab836fa220437ff0e8943`.

Of 2,000 height-11 two-list words tested, 1,829 already forced a red traversal with one vertex per slot. The best avoiding allocation among the remaining 171 reached 25 vertices. The unrestricted proof settles this pair; it does not settle the conjecture in general.
