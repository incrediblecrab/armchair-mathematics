I do not know a pre-paper counterexample to the \((k,k)\) analogue. **Of the three proposed searches, the cubic matching family and the weighted Cayley family can both be ruled out from the definitions.** The three-vertex gluing search remains unresolved. The classical tools here are directed Menger and Hall’s theorem in the bipartite \(k\)-extendability framework of Plummer’s *On \(n\)-extendable graphs* (1980). The family exclusions below are deductions, not claims attributed to that paper.

**1. Three-vertex gluing: use tight Hall sets as arc certificates.** Form a bipartite graph with an identity perfect matching \(i_Li_R\) and an edge \(i_Lj_R\) for each arc \(i\to j\). For a set \(X\) of left-side labels, its right-neighbor labels are \(B(X)=X\cup N_D^+(X)\). The Hall surplus test for strong \(k\)-connectivity is
\[
|B(X)|\ge |X|+k \qquad (1\le |X|\le n-k).
\]
Thus, in a passing candidate, \(i\to j\) is essential **exactly when** some \(X\) attains equality and \(i_Lj_R\) is the sole edge from \(X\) to \(j_R\). The paper’s separating set is then explicitly \(B(X)\setminus(X\cup\{j\})\): it has size \(k-1\), and after the arc deletion \(X\) has no surviving exit. One scan of the tight sets can therefore mark *all* essential arcs, without mistaking “removal creates a \((3,3)\) vertex” for essentiality. The gluing argument certifies connectivity of the host, not minimality of a pruned candidate.

**2. Cubic graph plus matching: every passing assignment has a removable arc in each leaf.** Let \(p,q\) be the two nonport vertices of a leaf. After deleting its ports \(a_i,b_i\), the pair \(\{p,q\}\) needs both an entrance and an exit. Its only external incidences are its two matching arcs, so, after relabeling, they are \(p\to s\) and \(t\to q\). Now the skeleton arc \(p\to q\) has three internally vertex-disjoint bypasses:
\[
p\to a_i\to q,\qquad p\to b_i\to q,\qquad
p\to s\leadsto t\to q.
\]
The middle path \(s\leadsto t\) lies entirely in the bidirected skeleton outside this leaf: the central triangle is still joined to \(c_0\) through the other leaves. Any two vertex deletions preserving \(p,q\) leave a bypass, so \(p\to q\) is removable. This excludes both block prescriptions without a heavy-forest assumption.

**3. Weighted Cayley digraph: twin classes give a counting contradiction.** First, an essential arc \(i\to j\) with \(d^+(i)>k\) and \(d^-(j)>k\) cannot enter a nontrivial independent twin class. To see this, take its tight witness \(X\) from item 1. We have \(1<|X|<n-k\): equality at the lower endpoint forces \(d^+(i)=k\), and at the upper endpoint the unique entrance from \(X\) forces \(d^-(j)\le k\). Also \(j\notin X\). If a twin \(j'\) belongs to \(X\), adding \(j\) adds no neighbor labels, violating Hall surplus. If \(j'\notin X\), removing \(i\) loses both \(j\) and \(j'\) from \(B(X)\), again violating surplus.

Now put \(b_g=w(g)-1\) and \(r=k-3\). Suppose a minimal candidate has no \((k,k)\) vertex. Some class has outdegree \(>k\), since otherwise degree balance forces every degree to equal \(k\). Every such class has a successor with \(b_h>0\), and **every** such successor has indegree exactly \(k\), by the twin observation. Hence
\[
P=\{h:b_h>0,\ d^-(h)=k\}
\]
is nonempty. Each \(g\in P\) has outdegree \(>k\), so its successors have total \(b\)-weight \(>r\), all of it in \(P\). But each \(h\in P\) has predecessors of total \(b\)-weight exactly \(r\), because the base has three predecessors per class. Counting \(b_gb_h\) on base arcs internal to \(P\) gives the contradiction
\[
r\sum_{g\in P}b_g
\;<\;\sum_{\substack{g\to h\\g,h\in P}} b_gb_h
\;\le\;r\sum_{h\in P}b_h.
\]
This excludes all the proposed weights at both \(k=4\) and \(k=5\); it uses only the base’s three incoming and three outgoing neighbors, not dihedral symmetry.
