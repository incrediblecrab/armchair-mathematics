REPORT:

**Both word boxes are ruled out for \(k=6\) at orders \(n\ge23\).** Every connected, induced \(P_6\)-free subgraph in that range has a dominating triple. Three cops can start on that triple and capture on their first move, so no candidate required a game fixed-point computation.

| Box | Induced \(P_6\) supports | Triangle branch | Triangle-free branch |
|---|---:|---:|---:|
| \(3\times3\times4\) | 48,384 | UNSAT, 424 RUP additions | UNSAT, 347 RUP additions |
| \(3\times4\times4\) | 222,912 | UNSAT, 5,329 RUP additions | UNSAT, 3,838 RUP additions |

Each SAT instance required at least 23 retained words, forbade every induced \(P_6\) support, and required every retained triple \(a,b,c\) to have a retained witness outside \(N[a]\cup N[b]\cup N[c]\). All four contradictions were independently replayed by reverse unit propagation.

The branches exhaust the connected cases. For a retained triangle, a safe witness must agree with each triangle vertex in a different coordinate. Ordering the vertices by that coordinate and relabeling symbols gives triangle `000,111,222` and witness `012`. Without a triangle, any retained edge normalizes to `000,111`. In the larger triangle-free box, the opening test initially admitted disconnected 23-word sets with four isolates. Requiring **no isolated retained word**, a necessary condition for connectivity, already made that branch UNSAT.

The hypothesis is therefore dead in the specified range. This exclusion is consistent with Sivaraman’s conjecture but does not settle it outside these boxes.
