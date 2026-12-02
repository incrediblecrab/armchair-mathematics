REPORT:
**The four-rank hypothesis is ruled out.** On \(K_{24}\), every coloring of blue height at most four contains a red \(P_8^{\mathrm{alt}}\) in at least one orientation or a blue \(C_4^{\mathrm{mon}}\). Thus any counterexample at \((a,b)=(8,4)\) must contain an increasing blue path on **five vertices**. This is consistent with the conjectured value \(24\), but does not prove it.

The joint SAT instance covered arbitrary rank interleavings and all 35 multiplicity tuples. Requiring ranks to increase along blue edges loses no height-at-most-four coloring: the longest increasing blue path ending at each vertex supplies its rank. Making every forward rank jump of two blue is also lossless: a blue monotone \(C_4\) must traverse ranks \(1,2,3,4\) and close from \(1\) to \(4\), so no jump of two can participate.

**Exact certificate:** The joint instance had 960 variables and 36,010 clauses and was UNSAT. An independent checker verified 296,439 RUP clause additions through the empty clause. SHA-256 of the checked additions: `a7aadb79e2abeb660eb68c1afa1c4b09419935eea6ea262d78726cfd937dc162`. The generator, CNF, proof, and check record were retained in `p8c4_midpoint_65pcl2rz/`.
