REPORT:

No counterexample. **The marked annulus \((H1\,H1\,V0\,V0)^6\) admits a coloring with every simple triangulated disk cap on its 12-vertex inner rim.** This rules out the hypothesis for the guarded-ear cap as well, without having to enumerate its words. It does not settle Conjecture 1.4 for other near-triangulations.

The reason is that the annulus can be completed to a planar triangulation without losing the coloring when the completion is removed. Write its outer boundary as \(q_0,t_0,\ldots,q_5,t_5\). Outside it, add the six chords \(q_jq_{j+1}\) (indices modulo six), cone the resulting hexagon to a new vertex, and guard one cone triangle. By Theorem 1.5, the completed triangulation has a coloring satisfying the open-neighborhood condition.

Delete the completion. **Only the six \(q_j\) lose neighbors.** Each \(q_j\) is a corner of an original guarded annulus triangle. Its three corners have distinct colors because its degree-three guard sees all three. Recolor each original annulus guard with the missing fourth color. Every corner now sees three colors on the other two corners and the guard, using only edges that remain. The guard still sees three colors, and its recoloring affects no vertex outside those corners. This repairs all six \(q_j\) simultaneously and leaves every cap color unchanged.

The exact computations agree with this argument:

- **Slit 20-vertex stack:** all 22,144 cyclically adjacent-distinct rim-word orbits under color permutation were realizable on the cap. For each of the 24 rim identifications, **6,687 orbits (160,476 labeled words)** passed the six-list filter. For the base identification, independent SAT tests on the 44-vertex disk and 46-vertex completed sphere agreed with the filter on every orbit: 6,687 accepted, 15,457 rejected. One sphere coloring failed at vertex 20 after deletion alone; the guard repair left zero failures.
- **Nine-gon cap with first band \((IOIOIOO)^3\):** all 429 triangulations passed in both annulus phases, with 64 certified inner-word orbits per triangulation in the even phase and 57–64 in the odd phase. These witnesses tolerate any subset of cap and first-band triangle guards.

Thus the filter genuinely rejects prescribed words, including \((012)^4\), but **no fixed disk cap can force it to reject every realizable word**.
