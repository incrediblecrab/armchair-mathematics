REPORT:
**Both searches exhausted without a counterexample.** Among unions of graph isomorphism classes, the exact maximum Sperner-family size under the VC bound is **5,005** on \(E(K_6)\) and **293,930** on \(E(K_7)\). The complete \(d\)-edge layer attains each maximum: it shatters every \(d\)-edge set, but the full trace is missing on every \((d+1)\)-edge set.

| Host \((n,d)\) | Graph classes | Width before VC constraints | Branching nodes | Nodes closed by width | Pending |
|---|---:|---:|---:|---:|---:|
| \(K_6\) \((15,6)\) | 156 | 6,435 | 5 | 12 | 0 |
| \(K_7\) \((21,9)\) | 1,044 | 352,716 | 360 | 8,379 | 0 |

The width calculation used integer max-flow on the spanning-subgraph order, weighting each class by its exact number of labeled graphs. For a shattered test set \(S\), each branch forbade a trace \(T\subseteq S\) by deleting **every** class with a labeling satisfying \(G\cap S=T\). Every family of VC-dimension at most \(d\) must survive at least one such branch. For \(K_7\), constraints from just **12 of the 148** ten-edge isomorphism types sufficed to close the search.

This rules out the proposed construction at both parameter pairs. It does not settle the conjecture for families without vertex-relabeling symmetry.
