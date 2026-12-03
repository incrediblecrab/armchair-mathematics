REPORT:

**No counterexample exists.** The proposed reduction can be sharpened enough to exhaust the search. In fact, for every connected graph in the question,
\[
s^-(G):=\sum_{\lambda_i<0}\lambda_i^2\ \ge\ 2\lambda_2+1.
\]
For a noncomplete graph \(t=\lambda_2\ge0\), so this gives
\[
2m\ge \lambda_1^2+t^2+s^-(G)
   \ge \lambda_1^2+(t+1)^2
   \ge 2\lambda_1(t+1).
\]
The paper’s Theorem 2, \(m\le\lambda_1R\), then proves **\(R\ge\lambda_2+1\)**. Complete graphs satisfy it directly. Here is the reduction and the exact finite computation establishing the square-energy bound.

**1. The proposed two-clique reduction holds.** Write \(E(M)\) for negative square energy. It is superadditive over compressions to mutually orthogonal subspaces: in
\[
E(M)=\max_{X\succeq0}\{-2\operatorname{tr}(MX)-\operatorname{tr}(X^2)\},
\]
one may restrict \(X\) to be block diagonal on those subspaces.

Suppose \(E(A)<2t+1\). We may take \(t>0\), since an induced edge already gives \(E(A)\ge1\). Choose a connected component \(H\) of each strict sign support of a \(t\)-eigenvector. Each has \(\rho(H)\ge t\), by restricting the eigenvector equation to that component. For any such \(H\), with \(k=\chi(H)\), Ando–Lin, Stanley and Wilf give
\[
E(H)\ge \frac{2|E_{\rm edges}(H)|}{k}
       \ge\frac{\rho(H)(\rho(H)+1)}{k}\ge\rho(H).
\]
The opposite component thus costs at least \(t\), so \(E(H)<t+1\). Consequently
\[
t\le\rho(H)<k\le\rho(H)+1<t+2,\qquad E(H)<k+1.
\]

For \(k\ge3\), an induced \(k\)-critical subgraph of order \(h\) costs at least \(h(k-1)/k\), by its minimum degree. Thus \(h\le k+2\). The only nonclique critical possibility is \(K_{k-3}\) joined to \(C_5\): indeed, the complement has maximum degree at most two, and its maximum saving in partitioning into cliques rather than singletons is \(h-k\le2\), unchanged by deleting any vertex. A triangle component loses a saving on deletion; on paths and longer cycles the saving is the matching number. Every nontrivial path and every even cycle admits a deletion lowering that number. This leaves only a \(C_5\) and isolates in the nonempty complement. But \(E(C_5)=3+\sqrt5\), which together with the remaining clique already exceeds \(k+1\). Hence \(H\) contains \(K_k\); for \(k=2\) it plainly contains an edge.

This proves the claimed clique-size bounds. After deleting the two cliques the residual energy is \(<3\). The exact four-vertex check found that all six connected four-vertex graphs have energy at least \(3\), giving precisely the proposed residual list, up to isolates. The proposed permutation obstruction also checks out: its characteristic polynomial is \(x^3(x-4)(x-2)(x+2)^3\), giving energy \(12\).

**2. A sign component must actually be a clique.** First consider a sign component \(H\) with core \(K_k\), \(k\ge3\). Outside its core there is at most one edge: the residual energy is \(<2\), whereas two disjoint edge components, or any connected induced three-vertex graph, already cost \(2\).

Let \(P=I-J/k\). For independent outsiders with core-incidence matrix \(B\), compress onto the core’s constant-orthogonal subspace and those outsiders. The diagonal blocks are \(-I,0\); each squared singular value \(u\) of \(PB\) contributes, **above the baseline \(k-1\)**,
\[
F(u)=u+\frac{\sqrt{1+4u}-1}{2}.
\]
This follows from the negative root of the corresponding \(2\times2\) block. Since \(F\) is concave and \(F(0)=0\), the total excess is at least \(F(\|PB\|_F^2)\). An outsider meeting \(d\) core vertices contributes \(d(1-d/k)\) to that squared norm. No outsider is universal to the core, since \(\rho(H)<k\). Two nonadjacent outsiders touching the core therefore give excess at least \(F(4/3)>2\), impossible. By connectedness, there are at most two outsiders, adjacent if there are two.

For **every \(k\ge7\)** all such extensions are excluded:

- If \(2\le d\le k-2\), the excess is at least \(F(10/7)>2\).
- If \(d=k-1\), the induced \(K_{k+1}-e\) has energy \(k-2+b^2\), where \(b>0\) satisfies \(b^2+(k-2)b=2(k-1)\). Substitution gives \(b>\sqrt3\), again exceeding the budget.
- Otherwise each outsider has at most one core neighbor, and at least one has one. If \(\alpha,\beta\) are the maximum Perron coordinates on core and outsiders, respectively, then \((\rho-1)\beta\le\alpha\) and \(\rho\alpha\le(k-1)\alpha+2\beta\). Hence \(\rho\le k-1+2/(k-2)\). But the energy is at least \(k-1+F(6/7)>k-1+7/5\ge\rho+1\), impossible.

For **\(3\le k\le6\)** I enumerated all remaining extensions. To reproduce the finite check, use one or two outsiders, adjacent in the latter case; enumerate multisets of \(k\) attachment masks on them, identifying interchange of the two outsiders. Omit disconnected extensions and universal attachments. For each literal adjacency characteristic polynomial, isolate its roots in rational intervals of width at most \(10^{-12}\). An interval \([a,b]\) contributes the rigorous lower bound \(\min(b,0)^2\) per root to the energy; the right endpoint of the largest root bounds \(\rho\) above.

| \(k\) | Rejected by \(\rho\ge k\) | Rejected by \(E(H)\ge\rho+1\) after that | Remaining extensions |
|---:|---:|---:|---|
| 3 | 2 | 7 | \(K_4-e\) only |
| 4 | 4 | 15 | None |
| 5 | 6 | 25 | None |
| 6 | 9 | 38 | None |

There were no undecided interval comparisons. For \(k=2\), bipartite symmetry gives \(E(H)=|E_{\rm edges}(H)|<3\), leaving only \(K_2,P_3\).

Neither nonclique exception can occur. For \(P_3\), its energy \(2<t+1\) forces \(t>1\), so the opposite component has at least three vertices and costs at least \(2\). The total is then at least \(4>2\sqrt2+1\ge2t+1\). For the diamond \(K_4-e\), its energy \((11-\sqrt{17})/2>3\) forces \(t>2\). The opposite component has at least four vertices and costs at least \(3\). Their combined energy exceeds \(2\rho(K_4-e)+1=2+\sqrt{17}\).

**3. The cross-edge search is exhaustive, including unbounded core sizes.** The two sign components are now cliques \(K_p,K_q\). Since \(t\le\min(p,q)-1\), their baseline \(p+q-2<2t+1\) forces \(p=q=k\). Less than one unit of excess energy remains. Any further vertex touching either clique costs at least one extra unit: a universal attachment gives \(K_{k+1}\), a partial attachment gives excess at least \(F(2/3)>1\) for \(k\ge3\), and for \(k=2\) it gives \(P_3\). By connectedness there are **no further vertices**.

Let \(C\ne0\) be the binary cross matrix and \(D=PCP\). Compressing to the two constant-orthogonal core subspaces gives eigenvalue pairs \(-1\pm\sigma_i(D)\). A singular value at least one exhausts the budget by itself; otherwise the excess is exactly \(2\|D\|_F^2\). If \(D\ne0\), then
\[
\|D\|_F^2\ge (1-1/k)^2.
\]
Indeed, at least \(k-1\) unordered pairs of rows differ after centering. Each such difference is a centered nonconstant integer vector, of squared norm at least \((k-1)/k\); the row-variance identity divides their squared-distance sum by \(k\). Thus **every nonzero \(D\) is excluded for \(k\ge4\)**. If \(D=0\), all rows or all columns of \(C\) coincide. Then \(\operatorname{rank}(A+I)\le3\) by grouping identical closed neighborhoods. Unless complete, the graph also contains an induced \(P_3\), giving a least eigenvalue at most \(-\sqrt2\), distinct from the at least \(2k-3\) copies of \(-1\). Hence its energy is at least \(2k-1\), again enough.

Finally I checked **every nonzero labeled cross matrix** for \(k=2,3\) by exact characteristic-polynomial root isolation, without cross-edge-count pruning. For \(k=2\), all 15 had energy at least \(3\): equality for the four single-edge matrices and the all-ones matrix. For \(k=3\), all 511 had energy at least \(5\): equality only for the all-ones matrix. Thus none meets the necessary strict budget \(E(A)<2t+1\le2k-1\). This closes the last cases rather than extrapolating from a finite search.
