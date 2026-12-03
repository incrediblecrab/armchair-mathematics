**I know of no certified counterexample. The first proposed family can be ruled out without enumeration**, for both \(k=2\) and \(k=3\). The ring and matching constructions remain useful tests, but neither by itself settles the higher-\(k\) question.

**1. First order: use König’s matching–cover theorem twice, once in each direction.** Assume the stated \(n=2k+2\) omission pattern. There are \(k\) disjoint \(Y\to X\) arcs: otherwise a vertex cover of at most \(k-1\) vertices meets all such arcs, and deleting it separates surviving vertices of \(Y\) from those of \(X\). Fix these \(k\) arcs and choose a different \(Y\to X\) arc \(e=yx\), possible since \(h=2k+1\). I claim \(e\) is noncritical.

Suppose deleting \(e\) and a set \(S\) of at most \(k-1\) vertices destroys strong connectivity. Let \(L\) be the vertices reachable from \(y\) and \(R\) the remaining survivors. Then \(x\in R\): otherwise a surviving \(y\)-to-\(x\) path could replace \(e\) in every path of \(D-S\). Both sides have at least two vertices, since \(y\) still has an out-neighbor and \(x\) still has an in-neighbor.

If \(L\) meets \(X\), then \(R\cap X=\{x\}\): each vertex of \(L\cap X\) omits at most one internal outgoing arc and must omit its arc to \(x\). Thus \(R\) meets \(Y\). Symmetrically, if \(R\) meets \(Y\), then \(L\cap Y=\{y\}\) and \(L\) meets \(X\). In this mixed case, every vertex in \(L\cap X\) or \(R\cap Y\) has an internal omission, so is an endpoint of the forward matching. No matching pair can contribute both endpoints, since its arc would go from \(L\) to \(R\). But the number of endpoints required is
\[
|L\cap X|+|R\cap Y|=2k+2-|S|-2\ge k+1,
\]
more than the \(k\) pairs can supply. The only remaining case is \(L\subseteq Y,\ R\subseteq X\), where one of the \(k\) fixed reverse arcs survives \(S\) and crosses from \(L\) to \(R\). This proves the claim. It excludes the omission family outright; the order bound \(n\ge9\) for \(k=3\) depends on the stated heavy-arc forest reduction, whose source I cannot independently confirm from memory.

**2. Ring: a control with genuinely critical high-to-high arcs.** Take three bidirected \(K_4\) blocks in a directed ring. Label each block \(0,1,2,3\) and join ports \(1,2,3\) to the same ports in the next block. Deleting any two vertices leaves every block strongly connected and at least one arc across every link. Yet each interblock arc has tail outdegree four and head indegree four and is critical: delete the heads of the other two arcs on its link. This tests exactly the nonlocal witness the ring search needs. It is not a counterexample: vertex \(0\) in each block has degree pair \((3,3)\).

**3. Matching search: tight Hall sets give direct digraph certificates.** Classical background is Plummer’s *On \(n\)-extendable graphs* (1980) and Lovász–Plummer’s *Matching Theory* (1986). Identify each matched pair with its left endpoint. If a nonmatching edge \(e=ab\) is the unique edge from a tight set \(U\ni a\) to \(b\), then
\[
S=M^{-1}\!\left(N_{G-e}(U)\right)\setminus U
\]
is the actual two-vertex separator: deleting \(e\) drops the neighborhood size from \(|U|+3\) to \(|U|+2\), and after deleting \(S\) no arc exits \(U\) toward the surviving head \(M^{-1}(b)\). For the zero-score test, the dispensable edges \(F\) must themselves form a matching. Force them, remove their endpoints, and test the remaining allowed graph for a perfect matching.

A useful control at every proposed order \(m\) is the circular band \(a_i b_{i+j}\), \(j=0,1,2,3\pmod m\). With the diagonal matching, jumps of length at most three give a directed cycle through all survivors after any two deletions. Every edge is indispensable by degree, yet **no** matching avoids \((4,4)\) edges. This distinguishes the two conditions the search must enforce: preserving extendability is not enough.
