REPORT:

**Both port cases are UNSAT.** No loopless internal adjacency matrix, repeated around the specified 24-vertex ring, produces a minimally strongly 3-connected digraph with the prescribed degrees. This rules out the ring hypothesis, not a counterexample to the higher-\(k\) degree conjecture in another family.

The direct SAT encoding required every selected internal \(y\to x\) arc to be the sole \(L\to R\) arc of a partition of all 24 vertices with \(|S|\le2\). For each port case, the degree equations, witness constraints, and 1,789 necessary connectivity clauses gave 1,912 variables and 8,769 clauses. Both instances were UNSAT before any candidate matrix or additional reachability cut was needed.

An independent projected-cut encoding also returned UNSAT in both cases. It found the same local obstruction in each: none of the four internal arcs from \(\{y_1,y_2\}\) to \(\{x_2,x_3\}\) had a possible criticality witness compatible with the degree constraints.
