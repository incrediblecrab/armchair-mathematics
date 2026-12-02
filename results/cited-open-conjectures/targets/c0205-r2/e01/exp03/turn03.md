REPORT:
**No counterexample exists in the tested three-block rings.** For block sizes \(b=5,6,7\), every minimally strongly 3-connected ring with the specified three-arc interfaces has a \((3,3)\) vertex.

| Block size | Order | Wiring classes up to relabeling | Classes proved UNSAT | Models checked in independent audit |
|---:|---:|---:|---:|---:|
| 5 | 15 | 9 | 9 | 28 |
| 6 | 18 | 10 | 10 | 226 |
| 7 | 21 | 10 | 10 | 894 |

The independent audit used no heavy-arc forest assumption. All 1,148 models it tested passed every deletion of at most two vertices, but each had a selected internal arc \(u\to v\) with three internally vertex-disjoint \(u\)-to-\(v\) paths avoiding that arc. At least one bypass therefore survives every allowed deletion, so the arc is not critical. The audit excluded those bypass configurations and reached UNSAT for every wiring, with no timeouts. The positive control passed all 172 vertex-deletion checks and had all 54 arcs critical, but all 18 vertices were \((3,3)\).

This rules out the hypothesis at the three requested sizes. It supports the \(k=3\) analogue **within this family**; it does not settle the general question or challenge the \(k=2\) theorem.
