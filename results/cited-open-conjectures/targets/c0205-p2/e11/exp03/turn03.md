REPORT:

The converse-join hypothesis is **ruled out**. For every strongly 4-connected join in the proposed family, with either specified wiring or any other port permutations, the exact score is **0/12**: none of the internal heavy arcs is critical. Exactly **96 of 108** arcs are critical—the 88 degree-critical arcs and the eight interface arcs. This excludes the construction, not a counterexample elsewhere for \(k\ge3\).

The computational check used two SAT-generated halves and all \(24^2=576\) labeled wiring pairs for each. All **1,152** joined graphs passed all **2,325** vertex-deletion sets, and deleting any single internal heavy arc preserved strong 4-connectivity in every case.

**Why the score is always zero.** Suppose an internal arc \(x\to y\), from \(P\) to \(Q\), were the sole \(L\to R\) arc of a partition \((L,S,R)\) with \(|S|\le3\). Write \(O\) for the other half. In \(D-S\), every vertex of \(L\) can reach \(x\) within \(L\), and \(y\) can reach every vertex of \(R\) within \(R\): a path leaving \(L\) must first visit \(x\), and a path reentering \(R\) must return to \(y\).

Both \(Q\cap L\) and \(P\cap R\) must be nonempty. Indeed, if \(Q\cap L\) were empty, then \(L\subseteq P\), since a path from \(O\) to \(x\) must enter through \(Q\). Also \(|L|\ge3\): a singleton tail has at most \(|S|+1\le4\) out-neighbors, and if \(|L|=2\), the non-tail has at most \(1+|S|\le4\); every \(P\)-vertex needs five. Some vertex of \(O\) survives in \(R\), so a path to it from \(y\) within \(R\) uses a vertex of \(P\cap R\). That vertex has at most \(5-|L|\) in-neighbors in \(P\), at most one in \(Q\) by the backward matching, and none in \(O\). Its indegree is at most three, a contradiction. Reversing arcs and exchanging \(P,Q\) gives the other nonemptiness claim.

Now \(Q\cap L\) needs at least four distinct external out-neighbors, by strong 4-connectivity. At most \(|Q\cap S|\) are in \(Q\), and none are in \(O\), so this requires at least \(4-|Q\cap S|\) backward arcs. Dually, \(P\cap R\) requires at least \(4-|P\cap S|\) backward arcs entering it. These counts are disjoint: an arc counted twice would go from \(Q\cap L\) to \(P\cap R\), a second \(L\to R\) arc. Thus the witness would require at least
\[
8-|Q\cap S|-|P\cap S|\ \ge\ 5
\]
backward arcs, but the half has exactly four. The same argument applies to the converse half. Exact enumeration of the projected partition sizes confirmed the obstruction: of 980 profiles surviving the preliminary bounds, 208 required at least five backward arcs, 300 required six, 288 required seven, and 184 required eight.
