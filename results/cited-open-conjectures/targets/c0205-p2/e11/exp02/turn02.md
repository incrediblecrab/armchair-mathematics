REPORT:

**The six-backward-arc hypothesis is ruled out, even with unrestricted forward arcs.** The exact SAT searches at \((n,\mathrm{width})=(18,5),(20,5),(18,6),(20,6)\) were all UNSAT, with 75, 85, 87, and 99 forward-arc choices respectively. None required a connectivity cut. All 14 ordered pairs of vertex-disjoint backward arcs gave the same obstruction, which proves the result for every \(n\ge6\).

**Certificate.** Vertices \(1,2,3\) each have only three possible incoming arcs. Minimum indegree three forces all of them, including \(1\to2,\ 1\to3,\ 2\to3\). Suppose a heavy arc \(e\) were critical. Deleting it leaves both semidegrees at least three. Criticality gives a set \(S\) of at most two vertices and a partition of the survivors into nonempty \(L,R\) with no \(L\to R\) arc in \(D-e-S\). Every vertex of \(L\) still has a successor in \(L\), and every vertex of \(R\) has a predecessor in \(R\). Thus each side contains a directed cycle, hence a backward arc. Write these arcs as \(b\to a\) in \(L\) and \(d\to c\) in \(R\). Their heads \(a,c\) are distinct members of \(\{1,2,3\}\).

- If \(a<c\), the forced arc \(a\to c\) crosses from \(L\) to \(R\).
- If \(a>c\), the forced arc \(b\to c\) crosses, because the backward neighbors of \(b\) form a prefix containing \(a\).

Neither crossing can be \(e\): its head \(c\) has indegree exactly three, whereas \(e\) is heavy. This contradicts criticality.

Consequently, a minimal member of this family has no heavy arc. If it also had no \((3,3)\) vertex, the indegree-three set \(Y\) would lie inside the outdegree-at-least-four set \(H\). Every arc from \(H\) would end in \(Y\), forcing \(4|H|\le3|Y|\le3|H|\), impossible since \(1\in Y\). Thus every minimal member has a \((3,3)\) vertex. This excludes the proposed family, not a counterexample to the general \(k=3\) conclusion.
