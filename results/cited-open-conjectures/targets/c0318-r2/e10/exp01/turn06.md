REPORT:

**At \(n=15\), the maximum is exactly \(208{,}012\).** The anchor-and-cover hypothesis is certified: no intersecting family of \(208{,}013\) triangulations exists. The family containing chord \(v_0v_2\) attains the bound, since deleting its ear tip leaves an arbitrary triangulation of the 14-gon, giving \(\binom{24}{12}/13=208{,}012\).

The computation covered all 742,900 triangulations in 24,834 dihedral orbits. Turn 4 certified all 528 two-ear anchor orbits (15,360 triangulations), with no uncovered members in their meeting pools. Turn 5 certified all 4,696 three-ear orbits (140,800 triangulations) in 296 groups. Each tested pool fit in \(208{,}012\) bins of pairwise chord-disjoint triangulations. If an intersecting family meets a peeled orbit, take the first such orbit and map a family member to its tested orientation. The whole family then lies in the certified pool and takes at most one member per bin.

The residual has **586,740 triangulations in 19,610 orbits**. Turn 1’s high-ear bins contain exactly one representative per residual orbit: 43 disjoint pairs and 6,508 disjoint triples. Taking all 30 dihedral images covers every member of each orbit \(O\) exactly \(30/|O|\) times. Thus the requested certificate has \(D=1\), every \(a_B=30\), and total cost **\(30(43+6508)=196{,}530\)**, below the target by 11,482. Peeling mattered: the unpeeled fractional-cover cost was certified to be at least \(208{,}012+11/2\).

**Replay:** use Turn 4’s anchor order (orbit 341 first, then the remaining two-ear IDs ascending), Turn 5’s class and group recipes, and the first 6,551 bins of Turn 1 with any low-ear attachments dropped. The anchor-recipe SHA-256 digests are `cf85f883b3eff7d384f9ba41e953f49229ab88a5d93ca4f6f663807ec540c7fc` and `8e2dc40e292c67b90eefac6822342f96fd0b2bdddd0026f1d2452bcaede9d5b4`, respectively.

This settles the unrestricted 15-gon case in favor of the conjecture, not the statement for arbitrary \(n\).
