REPORT:

**All three interface positions were UNSAT.** No spanning subdigraph of any of the three specified 17-vertex templates is both minimally strongly 3-connected and free of a \((3,3)\) vertex. This rules out the branching-clique hypothesis, not the general \(k=3\) extension.

| Common position \(j\) | Distinct cuts after screening | Removable arcs in four models passing all 154 intact checks | Exact result |
|---|---:|---|---|
| 1 | 31,112 | 80, 61, 43, 41 | UNSAT |
| 2 | 33,510 | 80, 54, 41, 40 | UNSAT |
| 3 | 30,740 | 80, 66, 46, 36 | UNSAT |

The removable-arc counts include central arcs and are sample results, not lower bounds. The exclusion comes from the full SAT check: for every present arc \(e\), it required a partition \(L,S,R\) with \(|S|=2\) in which \(e\) was the sole \(L\to R\) arc. A smaller blocker can be padded to size two while preserving the endpoints. It suffices to retain inclusion-minimal crossing sets: if a larger set is hit only by \(e\), intact connectivity forces every contained cut to be hit by \(e\) as well.

Each position reduced to **204 inclusion-minimal crossing sets and 660 eligible arc–cut witnesses** over 104 possible arcs. None admitted an assignment satisfying intact connectivity, the joint-free degree conditions, and criticality of every present arc.
