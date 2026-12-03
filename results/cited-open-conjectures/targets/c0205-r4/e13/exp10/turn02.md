REPORT:

**Both path-block families are ruled out.** Conditional on a strongly 5-connected contraction, at most 14 heavy entries can have simultaneous Hall witnesses in either family. Order 20 needs 16; order 24 needs 18.

| Order | Heavy entries required | Pure-row witnesses, at most | Pure-column witnesses, at most | Mixed witnesses, at most | Shortfall |
|---:|---:|---:|---:|---:|---:|
| 20 | 16 | 2 | 2 | 10 | 2 |
| 24 | 18 | 0 | 0 | 14 | 4 |

**Pure witnesses.** I enumerated all 1,023 nonempty subsets of high rows at order 20 and all 4,095 at order 24, then repeated on columns. For a pure row shore \(A\), let \(H(A)\) and \(K(A)\) be its high- and low-column neighbors. Strong 5-connectivity requires at least \(|A|+5\) neighbors: otherwise deleting the at most four external neighbors separates \(A\). A sole-entry rectangle forces equality, so \(|K(A)|=|A|+5-|H(A)|\).

At order 20, exactly 12 `(shore, heavy entry)` options survived the subset expansion, matching, and degree bounds; each required six low columns. To test coexistence, I used \(|K(A\cup B)|=|K(A)|+|K(B)|-|K(A)\cap K(B)|\), bounding the intersection below by \(|K(A\cap B)|\), and required disjoint row shores at a shared head. The resulting compatibility graph had 12 maximal cliques, all of size two. At order 24 no individual option survived. Transposition gave identical results.

**Mixed witnesses.** Let \(U,V\) be the nonempty sets of low rows and low columns in the two shores. Their neighborhood sizes sum to at least \(|U|+|V|+10\) by expansion. Since the shores total \(n-4\), high neighbors contribute at most \(|U|+|V|+4\); the six light edges contribute at most six. Equality forces every light edge \(ij\) to have exactly one of \(i\in U,\ j\in V\).

Fix an isolated light edge \(ij\). One always exists: a light-edge vertex cover of size four would disconnect the contraction, so five light edges form a matching, and the sixth can meet at most two of them. If \(i\in U\), assign the witness to its high head, a nonneighbor of \(i\); otherwise assign it to its high tail, a nonneighbor of \(j\). Shared-head row shores and shared-tail column shores are disjoint, so no assignment is repeated. Each endpoint has five high neighbors, giving at most \(2(n/2-5)=n-10\) mixed witnesses. The computation gave this bound for the prescribed order-20 matching and all 139 normalized order-24 placements of the sixth edge.

No candidate reached deletion replay. The hypothesis is dead for these two families, not for general \(k=5\); the result is consistent with the \((k,k)\)-vertex conclusion but does not prove it.
