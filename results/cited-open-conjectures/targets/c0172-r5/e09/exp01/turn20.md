REPORT:

**No counterexample was found.** For seams of 4–8 vertices, the search ruled out **every fully marked cap, of any size**, for two infinite families of partially marked sides \(A\): triangulated polygons, and rings of three or more of the all-equal/exactly-two sectors from the research log, in arbitrary order and orientation, with the seam on the outer rim.

The decisive certificate was an **auxiliary disk** \(C\). Let \(R^*\) be the Kempe-pruned set of proper seam traces that cannot satisfy \(A\) off the seam. A counterexample cap \(B\) would need its entire proper trace set inside \(R^*\). If \(C\) has no proper trace in \(R^*\), this is impossible: gluing the cores of \(B\) and \(C\) along the seam gives a planar graph, so the Four Color Theorem gives them a common trace. On the marked graph, giving each tip the color missing from its three corners satisfies the tip and all three corners in their **actual open neighborhoods**. No properness was imposed on unmarked \(A\).

| Exact search | Result |
|---|---|
| All rooted disk cores with at most three vertices off a 4–6 vertex seam, or two off a 7–8 vertex seam | All **21,059,592** path–marking cases excluded for arbitrary \(B\). |
| Disk cores through 11 vertices with no nonfacial triangular pocket | **257,159 of 257,787** rooted core/path entries excluded for every marking, accounting for **1,293,190,792** path–marking cases. The remaining 628 entries were inconclusive, not hits. |
| Forcing-sector rings | Outside arcs of length at least three reduced to **17** representatives. Ten six-sector cases failed the all-rainbow witness test; marking-dependent certificates covered all **\(10\cdot2^{60}\)** markings, with **320** direct open-neighborhood witness checks. |

The printed inconclusive examples illustrate why a surviving trace set is not a counterexample. Their seam contains the entire boundary of \(A\), which rules them out **for every marking**: every outer vertex of the glued disk is then protected by a cap triangle with a tip. Cone the outer face, apply Theorem 1.5, remove the cone vertex, and reset the cap tips to their missing colors. Every vertex that lost a neighbor now sees three colors in a cap \(K_4\); resetting tips changes no off-cap neighborhood.

The seam strategy is therefore **ruled out for the families above**, not in general. A viable example still needs an unprotected outer vertex off the seam and an actual cap realizing only rejected traces. No such pair was obtained, and the computation does not disprove Conjecture 1.4.
