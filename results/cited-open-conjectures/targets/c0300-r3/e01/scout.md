I know of no explicit counterexample. **The omitted-vertex hypothesis is impossible for every \(k\)**, not just \(k=1,2\). The Petersen planarizations and three-edge gluings remain candidates, not counterexamples. A fractional obstruction would refute the conjectured extension, not the historical statement that Heckman and Thomas conjectured it.

**Tight Hamiltonian graphs.** Suppose \(n=8k\) and \(\alpha(G)=3k\). For any vertex \(v\), deleting its closed neighborhood leaves a triangle-free subcubic planar graph on at least \(8k-4\) vertices. By the Heckman–Thomas independence bound,
\[
\alpha(G-N[v])\ \ge\ \left\lceil 3(8k-4)/8\right\rceil=3k-1.
\]
Adding \(v\) gives a maximum independent set containing it. Hamiltonicity is unnecessary. A different SAT target would be a **triple** \(T\) met at most once by every maximum set. Then \(w(v)=2+\mathbf1_{v\in T}\) has total \(16k+3\) and maximum independent weight at most \(6k+1\): a smaller set can use all three bonuses but has at most \(3k-1\) vertices. Since \(8(6k+1)<3(16k+3)\), such a triple would suffice. I know no example.

**Petersen planarizations.** Kuratowski’s theorem gives an exact way to generate the deletion candidates: in a subcubic graph a \(K_5\) subdivision is impossible, so the inclusion-minimal planarizing edge sets are precisely the minimal edge sets hitting every \(K_{3,3}\) subdivision. Simultaneous rotations and reflections of the two indexed layers safely reduce the list. For the LP, the classical reference is Scheinerman and Ullman’s *Fractional Graph Theory* (1997). A useful distinction for a negative search: an \((8t:3t)\)-coloring for **any** positive integer \(t\) certifies feasibility; failure to find an \((8:3)\)-coloring does not certify infeasibility.

**Three-edge gluings.** Brinkmann and McKay’s `plantri` gives a small exhaustive source: dualize simple plane triangulations of minimum degree at least four on at most **10 vertices**. These give exactly the triangle-free cubic polyhedra on at most 16 vertices: the dual order is \(n/2+2\), and every triangle in a cubic polyhedron is facial. Bipartite pieces can be deprioritized. Their terminals lie in one bipartition class, so the glued graph maps homomorphically to the other intact graph: map the terminal class to its deleted vertex, the opposite class to any neighbor of that vertex, and leave the other piece fixed. Thus this gluing cannot raise the fractional chromatic number above that of the other intact graph.

The subdivided-\(K_4\) piece gives an **exact boundary-LP check**. After deletion it is the cycle \(zursvz\) with tail \(zqp\) and terminals \(u,v,p\). Its minimum probability of selecting at least two terminals is **\(1/8\)**: the inclusion events for \(u,v\) both avoid that for \(z\), so their overlap is at least \(3/8+3/8-(1-3/8)=1/8\). For attainment, draw uniformly from eight labels and select vertices carrying the drawn label:
\[
z=p=123,\quad u=458,\quad v=678,\quad r=167,\quad s=245,\quad q=468.
\]
Adjacent vertices have disjoint labels, every vertex has demand exactly \(3/8\), and only label \(8\) selects two terminals.
