REPORT:
**The \(k=4\), three-layer family with successive \(A\to B\) counts \(1,2,3\) is excluded.** The exact maximum simultaneous witness coverage is **0/18**: in every strongly 4-connected completion, deleting any heavy arc preserves strong 4-connectivity. Both normalized cases—degree-two endpoints adjacent or nonadjacent—were UNSAT even when only **one** heavy arc was required to have a witness.

An independent enumeration checked this directly from the cut definition. For each interface, let \(a,b\) count the \(A,B\) tails in \(U\), and \(c,d\) the \(A,B\) heads in \(W\). Enumerating the four binary blocks and matching their margins gave the following numbers of feasible \((a,b,c,d)\) quadruples:

| Interface \(A\to B\) count | No \(U\to W\) arc | Exactly one \(U\to W\) arc, heavy |
|---:|---:|---:|
| 1 | 84 | 17 |
| 2 | 106 | 26 |
| 3 | 124 | 36 |

Joining these tables cyclically over all layer partitions gave **zero** profiles with one heavy crossing on one interface and no crossing on the other two, for every \(|S|=0,1,2,3\). This rules out criticality: if deleting a heavy arc \(u\to v\) broke strong connectivity after deleting \(S\), the vertices reachable from \(u\) would form a shore \(U\) whose sole crossing in the original graph was \(u\to v\).

The maximum is attained, not vacuous. One completion has successive transfer-matrix row masks `[30,15,15,15,227,241,244,248]`, `[15,204,15,15,242,241,241,62]`, and `[15,197,29,15,248,242,47,242]`. In each layer, indices 0–3 are \(A\), 4–7 are \(B\), and bit \(j\) denotes head \(j\) in the next layer modulo three. It passed **2,325/2,325** vertex-deletion checks. Exactly **90/108** arcs are critical: all 90 light arcs and none of the 18 heavy arcs.

This excludes the specified family, not the general \(k\ge3\) analogue. It supplies no counterexample and does not challenge the \(k=2\) theorem.
