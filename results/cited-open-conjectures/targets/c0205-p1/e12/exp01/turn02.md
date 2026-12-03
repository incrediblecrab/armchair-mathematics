REPORT:

All four shards are UNSAT. **The specified order-12 involution cannot yield a counterexample.** The computation used 72 arc-orbit variables shared by all witnesses; the witness cuts themselves were not required to be invariant.

| Fixed heavy arc of \(b'\) | Indegree-five vertex | Exact result |
|---|---|---|
| \(b'\to a\) | \(a\) | Strong heavy-tree control passed 79/79 deletion checks. Either \(b\to a\) or \(b\to z\) could be critical separately, but not both together. |
| \(b'\to a\) | \(z\) | Degrees and fixed arcs already UNSAT. |
| \(b'\to z\) | \(a\) | Degrees and fixed arcs already UNSAT. |
| \(b'\to z\) | \(z\) | Strong heavy-tree control passed 79/79 deletion checks. Either arc could be critical separately, but not both together. |

There is a direct reason for the joint failure. Write \(F=\{a,b,b',z\}\). Both \(a\to z\) and \(z\to a\) are present: the latter is prescribed, and the former is forced because \(a\) has odd outdegree and the exchanged matching uses neither \(a\to b\) nor \(a\to b'\). Since \(b\) has outdegree four, it has an outneighbor outside \(F\). From there, strong connectivity of \(D-\{b,b'\}\) gives a path to a first head \(t\in\{a,z\}\).

Choose a shortest \(b\)-to-\(t\) path with nonempty interior entirely outside \(F\). It and its involution image are internally disjoint: meeting at unequal positions would give a shorter such path by splicing, while meeting at equal positions would fix an interior vertex. The other head gives a third, two-arc bypass. Thus deleting \(b\to t\) preserves strong 3-connectivity: no two deleted internal vertices can block all three bypasses.

So at least one of the 12 heavy arcs is removable. This excludes the fixed-point pattern, not the asymmetric order-12 case or the general \(k=3\) analogue.
