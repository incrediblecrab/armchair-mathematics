REPORT:

No counterexample was found. The exact computations favor the four-hive hypothesis for \(\eta=1\), but do not prove it. Of the 781 minimizing-facet orbits in rank eight, the infeasibility screens excluded a fiber with at most three integer hives on **773**: all 93 orbits of representative rank 2, all 369 of rank 3, and all 311 of rank 4. **Only the eight Weyl-facet orbits** (rank 1, dual to rank 7) remain unresolved. These screens imposed total wall cost \(\le13\) and side costs \(\le9\), with no gap-size cutoff.

Two exact projections narrow what remains:

- When each side has equal-part block lengths \((2,2,2,2)\), only 32 minimizing-facet orbits have a nonempty parameter domain. For each, the integer projection onto boundaries admitting fewer than four hives was empty. This test counted across the disjoint defect classes.
- After normalizing \(\mu_8=0\), the direct LR-tableau test excluded **every** admissible Horn-strict boundary with \(\mu_1=2\) or \(3\): all 121,620 gap cells already had four tableaux at their minimum gaps. For \(\mu_1=4\), it also excluded all 8,688,554 cells tested where some \(\nu_i-\lambda_i\) is \(1\) or \(3\). The all-\(2\) shift profile was not tested. These are unbounded families in \(\lambda\): once adjacent skew rows cease to overlap, enlarging their gap no longer changes the tableaux.

**Explicit check in the unresolved Weyl region.** Take
\[
(\lambda,\mu,\nu)=
\bigl((5,4,3,2,1,0,0,0),\ (3,2,2,1,0,0,0,0),\ (6,5,4,3,2,1,1,1)\bigr).
\]
Its side costs are \((3,7,3)\), and its minimum Horn slacks by rank are \((1,2,2,2,2,2,1)\). The facet \(\lambda_4+\mu_5-\nu_8=1\) has seven defect locations; their exact counts are \((11,4,0,0,0,0,0)\), totaling **15**. Direct reverse-row LR enumeration gives:
```text
11123234  11213234  11223134  11231234  11232134
11234123  12113234  12123134  12131234  12132134
12134123  12311234  12312134  12314123  12341123
```
Thus four *occupied defect classes* are not necessary for four hives. This is a positive check, not a coefficient-three example. The 773-orbit result is solver evidence; a standalone infeasibility proof archive was not retained for every orbit. No boundary with base count three and a stretch violating both proposed laws was obtained.
