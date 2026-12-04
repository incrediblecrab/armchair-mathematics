REPORT:

No counterexample survives either template. Together with the reductions in the research log, the exhaustion establishes
\[
\operatorname{sat}(s+9,K_s\vee P_4)=\binom{s}{2}+9s+6\qquad(s\ge4).
\]
This settles the \(k=4,r=5\) slice, not the general conjecture.

The benchmark enumeration gave \(\operatorname{sat}(9,P_4)=6\): the saturated component multisets on nine vertices numbered \(2,3,2,1\) at \(6,7,8,9\) edges, respectively, and none had fewer edges. Thus an improvement requires \(m=e(\overline G)>\binom92-6=30\).

| Two-vertex cover of \(F[B]\) | \(m\) | Rooted representatives | Target-free hosts | Most missing edges repaired | Saturated |
|---|---:|---:|---:|---:|---:|
| Unique | 31 | 208 | 208 | 8 | 0 |
| Unique | 32 | 36 | 36 | 0 | 0 |
| Unique | 33 | 7 | 7 | 0 | 0 |
| Nonunique | 31 | 16 | 16 | 4 | 0 |

For the unique cover, the enumeration varied the edge between its vertices, the multiplicities of the three nonempty neighborhood types outside it, and all admissible cross-edge assignments for each core with at most two host edges. For the nonunique cover, it varied how many endpoints of \(uv\) see the degree-six vertex \(c\) and assigned the labels \(u,v\) to the six matched core vertices up to symmetry.

The repair test used **every five-vertex omission**. Since \(\overline{P_4}\cong P_4\), the retained complement fits the target exactly when it has at most two edges, or has three edges with nonzero degree sequence \(2,2,1,1\). For each \(xy\in E(F)\), the same test was applied after deleting \(xy\), retaining both endpoints. All 267 hosts were target-free; none came close to saturation. Even the best repaired only 8 of 31 missing edges.
