REPORT:

**The local hypothesis is true.** Every five-partite tournament with three vertices per class and all outdegrees in \([4,8]\) contains a 2-balanced cycle. The computation also proves that every regular five-partite tournament with five vertices per class has **at least 26,800 of its 100,000 two-per-class selections** containing a directed Hamilton cycle. This settles \((c,r,k)=(5,5,2)\) in favor of Conjecture 1.2, not the general conjecture.

The certificate uses a ten-vertex selection \(S\). Let \(N_j\) count its vertices with \(\min(d_S^+,d_S^-)=j\), and set \(W(S)=4(N_0+N_1)+N_2\). **Every non-Hamiltonian selection has \(W(S)\ge4\).** If its minimum semidegree is at least 3, Proposition 2.5 gives a Hamilton cycle. If it is 2, reversal and relabeling leave two possible outneighbor profiles for a minimum vertex: \((2,0,0,0)\) and \((1,1,0,0)\). Forbidding a Hamilton cycle by rooted subset-path DP while requiring \(N_2\le3\) gave UNSAT in both cases, with 4,558 and 10,506 independently checked RUP additions.

For the 15-vertex hypothesis, score each vertex by summing its contribution to \(W\) over all ways to choose two vertices in each *other* class. If all \(3^5=243\) selections failed, the vertex scores would sum to at least \(4\cdot243/2=486\), since there are two choices of partner in the vertex’s own class. Exact profile enumeration left only three possibilities for a maximum-score vertex, up to reversal and relabeling:

| Root profile | Score | Independently checked RUP additions to contradiction |
|---|---:|---:|
| \((0,0,2,2)\) | 36 | 52,008 |
| \((0,1,1,2)\) | 51 | 143,508 |
| \((1,1,1,1)\) | 60 | 89,480 |

In all three cases, forbidding even the cycles that split at two same-class vertices into paths each visiting the other four classes once was UNSAT. The two paths’ class orders were **independent**. Turn 6 gives the certificate generator and the CNF and proof hashes.

For the regular 25-vertex target, the maximum vertex score over all 12 degree-10 profiles is 2,928, attained at \((2,2,3,3)\). Each vertex has four choices of same-class partner, so at most \(25\cdot4\cdot2928/4=73{,}200\) selections can have \(W\ge4\). The remaining **at least 26,800** are Hamiltonian. No counterexample survives at this parameter.
