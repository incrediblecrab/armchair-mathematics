REPORT:

The hypothesis is **ruled out**. Every 10-regular orientation of \(K_{5,5,5,5,5}\) has at least **54,100 distinct selections** of three vertices per class that contain a directed Hamilton cycle. Each such cycle is 3-balanced. This settles \((c,r,k)=(5,5,3)\), not the full conjecture.

**Exact certificate.** There are \(\binom53^5=100{,}000\) selections. Call a selected vertex bad if its induced outdegree is outside \([4,8]\). Fix a vertex and let \(d_1,\ldots,d_4\) be its outneighbor counts in the other classes, so \(\sum_j d_j=10\). The coefficient of \(x^h\) in
\[
\prod_{j=1}^4\left(\sum_{a=0}^3 \binom{d_j}{a}\binom{5-d_j}{3-a}x^a\right)
\]
counts the choices in those four classes giving it outdegree \(h\). Enumerating all profiles in \(\{0,\ldots,5\}^4\) with sum 10, the maximum coefficient sum for \(h\le3\) or \(h\ge9\) was **306**, attained at \((2,2,3,3)\) up to permutation. There are \(\binom42=6\) ways to finish the selection in the vertex’s own class. Hence at most \(25\cdot6\cdot306=45{,}900\) selections contain any bad vertex.

In each of the remaining **at least 54,100** selections, every vertex has total degree 12, so **both** its indegree and its outdegree lie in \([4,8]\). Thus \(\Delta^0-\delta^0\le4\), exactly the threshold \((15-3-2\cdot3+2)/2=4\) in Proposition 2.5. The induced orientation therefore has a Hamilton cycle.

**Seed-merger experiment.** Of 256 SAT orientations, 242 admitted a one-cut-per-seed merger. All 14 that did not still had an unrestricted 3-balanced cycle. The search added 2,786 witnessed-cycle clauses and stopped at its model budget, **not** at UNSAT. The universal exclusion comes from the count above, independent of seed orders. The corresponding counting-obstruction CNF and checked 26-addition LRAT refutation were retained as `balanced553-7f333a44/cover-exclusion.cnf` and `balanced553-7f333a44/cover-exclusion.lrat`.
