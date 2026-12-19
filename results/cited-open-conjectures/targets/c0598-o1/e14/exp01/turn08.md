REPORT:

**Three cops suffice in the stated subclass.** The exact computation rules out every finite \(P_6\)-free counterexample with a dominating \(K_4\) and a marked pair leaving exactly five vertices undominated. It does not settle Sivaraman’s conjecture outside this subclass.

Label the clique \(0,1,2,3\), park cops at \(0,1\), and write \(R=\{4,5,6,7,8\}\) for the undominated vertices. On each induced seed \(H\), I computed the robber’s fixed-point sets for a mobile cop at \(y\), starting with \(W_0(y)=R\setminus N_H[y]\) and retaining \(r\in W_t(y)\) exactly when
\[
\forall z\in N_H[y],\qquad N_H[r]\cap W_t(z)\ne\varnothing.
\]
A loss is conclusive for **every completion**: adding vertices can give the mobile cop more moves, but cannot add a safe robber reply outside the exact territory \(R\).

After imposing the stated cell constraints and adding a compulsory winning \(0\)-private reply, vertex \(9\), three branches remained. In every row, with the robber at \(9\), the cops move \(1\to1,\ 3\to0,\ 2\to y\). The two displayed sets are disjoint, so the required start loses.

| Residual edge code | \(N(9)\cap R\) | \(y\) | Fixed-point set \(W_\infty(y)\) |
|---:|---|---:|---|
| 413 | \(\{4,6\}\) | 5 | \(\{7,8\}\) |
| 413 | \(\{4,6,8\}\) | 8 | \(\{5,7\}\) |
| 427 | \(\{4,7,8\}\) | 5 | \(\{6\}\) |

Here \(4,5\) see only mark \(2\); \(6,7\) see only mark \(3\); and \(8\) sees both. Edge-code bits index pairs of \(R\) in lexicographic order, least significant first.

**Independent check without the paw or cell-size assumptions:** Across all six possible residual cell-size splits with both private cells nonempty, 5,496 of 6,144 labeled seeds were \(P_6\)-free. Of these, 680 passed the initial parking and omission-switch tests; only 10 admitted a \(0\)-private attachment not yet ruled out. Up to relabeling, those 10 gave just two families of possible territory neighborhoods: \(\{\{5,7,8\}\}\) and \(\{\{4,6,8\},\{5,7,8\}\}\), both with \(P_2=\{4,5\}\).

Neither family permits a winning start \(r\in P_2\). Switching the omitted mark to \(0\) or \(1\) requires winning replies \(x_0,x_1\) whose territory neighborhoods both contain \(r\). Those neighborhoods must be incomparable: if \(N(x_0)\cap R\subseteq N(x_1)\cap R\), then from \(x_0\) the cops can occupy \(0,1,x_1\), covering every reply. The reverse inclusion fails symmetrically. In the only family with two incomparable sets, their intersection is \(\{8\}\), disjoint from \(P_2\). Thus no branch remains unresolved and no candidate counterexample survives.
