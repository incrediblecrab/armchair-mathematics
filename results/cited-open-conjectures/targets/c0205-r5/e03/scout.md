I don’t know of a pre-paper construction that gives a certified counterexample. The strongest reduction I can justify is for **hypothesis 2: for a fixed pair of caps, either all 36 choices of bijections work or none does.** This follows from the vertex-deletion definition; it does not require a published splicing theorem.

**2 — Test each cap before joining it.** Call \((P,S,Q)\) a private cut for \(e\) if \(|S|=k-1\) and \(e\) is the only arc from \(P\) to \(Q\). For \(k\ge3\), an internal arc \(e\) of a cap rooted at \(z\) is critical after splicing **if and only if** it has a private cut in the original cap satisfying
\[
z\notin S
\quad\text{or}\quad
\min\bigl\{|P\cap N^-(z)|,\ |Q\cap N^+(z)|\bigr\}\le1.
\]
Thus a cut using the root need not be discarded. If \(P\) contains just one predecessor of \(z\), put the opposite piece on \(Q\) and delete that predecessor’s matched endpoint instead of \(z\). The one-successor case is dual.

For necessity, a private cut in the join must delete at least \(k-2\) vertices in \(e\)’s own piece: otherwise that piece, even after losing its root, is still strongly 2-connected and has a path from the tail to the head avoiding \(e\). So at most one vertex was deleted in the opposite piece. Its survivors are strongly connected and lie on one shore. If no opposite vertex was deleted, contract that piece back to \(z\) on its shore. If one was deleted, put \(z\) in the separator instead: the deleted vertex could block at most one crossing arc in the relevant direction, since those arcs form a matching. This gives exactly the criterion above.

The join itself is strongly \(k\)-connected: if each piece loses at most \(k-2\) vertices, both remain strong and each crossing matching survives; if all \(k-1\) deletions are on one side, the intact opposite piece acts as the removed root. Every crossing arc is critical by the matching cut. Consequently, **one one-defect cap passing the displayed test for every internal arc suffices**: join it to its reversal. A cap failing the test cannot be rescued by a different partner.

**1 and 3 — Use Hall’s theorem and the classical bipartite \(k\)-extendability framework** (Plummer, *On \(n\)-extendable graphs*, 1980). Split each vertex into a row and a column, put the diagonal perfect matching in \(B\), and add edge \(u_Lv_R\) for each arc \(uv\). The exact strong-connectivity test is
\[
|N_B(A)|\ge |A|+k \qquad(1\le |A|\le n-k),
\]
since \(N_B(A)\) consists of the columns for \(A\cup N_D^+(A)\). In a strong candidate, \(u\to v\) is critical exactly when some such \(A\) attains equality and \(u_Lv_R\) is the **unique** edge from \(A\) to \(v_R\). The private separator is then \(N_D^+(A)\setminus\{v\}\). At \(n=10,k=3\) this gives **967 shores** instead of 11,430 ordered cuts, and the same pass identifies *all* critical arcs. When using published extendable families as candidates, the distinction is important: only **off-diagonal** edges must be critical.

**3 — Count the forced-reverse tree shards by contraction.** For a prescribed forest of heavy reverses, contract it in \(K_{7,7}\), retain parallel edges, and use Kirchhoff’s matrix-tree theorem. The count is exactly the number of labeled heavy spanning trees containing those reverses. To make the shards disjoint, prescribe the *exact* intersection with the six reverses and delete the forbidden ones before counting. This checks coverage of the tree stage, not simultaneous realizability of the local witnesses.

These are search reductions, not an exhausted shard or an explicit counterexample; they give no basis for declaring the quoted statement false.
