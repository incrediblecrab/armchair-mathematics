REPORT:

**The saturation hypothesis holds at all three orders.** No graph \(H\) on 20, 22, or 24 vertices with \(\Delta(H)\le7\) has the property that every missing edge completes a member of \(F\) using that edge. The computation ruled this out even without requiring \(H\) to be \(F\)-free.

The exclusion splits into three exhaustive cases. A *punctured* witness has every required cross-edge except the designated missing edge; edges within parts are unrestricted.

| Witness case | Exact certificate |
|---|---|
| Some hole completes \(K_{3,7}\) | Plant the punctured witness and enumerate all possible witness roles at a vertex on its three-shore. The maximum supporter score is **23** if the seven-shore spans fewer than six edges, and **29** otherwise. The required scores at orders 20, 22, and 24 are **35, 43, and 51**. All six integer bounds have checked refutations. |
| No hole completes \(K_{3,7}\), but some hole completes \(K_{5,5}\) | The planted witness leaves at most **22** edges from its vertices to the outside. This reduces the search to five cases for the planted neighbors of one outside vertex: none, one regular, one endpoint of the puncture, two regulars on the same shore, or two regulars on opposite shores. All five CNFs were UNSAT; an independent unit-propagation checker replayed all **8,433** proof additions. |
| Neither rectangle is used | With an adjacent degree-seven closed-twin pair, all **40** incidence profiles fail, by at least **6** incidences. Without such a pair, every hole needs at least three common neighbors. The incidence bound allows at most **3** edges in any vertex neighborhood at order 20, **0** at order 22, and no feasible vertex degree at order 24. Every remaining template except \((1,1,7)\) needs at least four such edges somewhere. Using only \((1,1,7)\) forces degree at least **13, 15, 17**, respectively, against the cap of seven. |

Turns 3, 4, and 6 give the certificate generators and checks. **No candidate counterexample remains in this search.** With the stated reduction to saturation, this excludes \(\delta(G)\ge 2k+2\) at \((\nu,k)=(20,5),(22,6),(24,7)\); it does not prove Conjecture 1.1 in general.
