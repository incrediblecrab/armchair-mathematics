REPORT:

**No counterexample exists in the proposed family.** At \((s,k,n)=(4,6,14)\), the benchmark is \(6+40+\operatorname{sat}(10,P_6)=55\). Every tested graph had 54 edges and 37 missing edges. Among all 275,275 assignments, no copy-free graph created \(K_4\vee P_6\) on more than **27 of 37** single-edge additions.

| Chords incident to | Assignments | Copy-free | Repaired all 4 deleted center edges | Best total among those repairing all 4 |
|---|---:|---:|---:|---:|
| Root or one chosen child | 157,300 | 107,290 | 694 | 20/37 |
| Either of two chosen children | 117,975 | 90,088 | 291 | 18/37 |

Counts are assignments, not isomorphism classes; repeated deletion endpoints were allowed. The exact copy test enumerated four-cliques whose vertices had degree at least nine and searched each common neighborhood for a simple six-vertex path, allowing extra edges. All 37 additions were tested separately for every copy-free representative.

One **27/37** example has a simple obstruction: add the triangle on the three children and delete all four center-to-root edges. Exactly the ten missing edges incident to the root fail; every other addition succeeds. Adding any one of those ten raises the root’s degree only from three to four, below the minimum degree five of \(K_4\vee P_6\). Since the original graph is copy-free, a new copy would have to use that edge. The proposed trade is therefore ruled out, without settling the conjecture outside this family.
