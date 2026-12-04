REPORT:

No counterexample exists at slack \(H=n-p-q=9\). The exact unrestricted maximum cardinality for every positive \(p,q\) is
\[
P=2\max_{0\le i\le4}S(p+2i,i)\,S(q+8-2i,4-i),
\qquad S(d,k)=\sum_{j=0}^k\binom dj.
\]
The maximum measure is \(P/2^{p+q+9}\). The boundary hypothesis holds: neither two boundary profiles nor a single boundary profile combined with interior profiles can beat the best disjoint product. This settles the tested slack, not the general conjecture.

**Boundary certificate.** Exhausting the 512 middle words with the shifted prefix test, including self-pairs, gives exactly ten boundary profiles. Their compatibility graph is the path \(S_0,L_0,S_1,L_1,\ldots,S_4,L_4\). For each of its nine edges, the common neighborhood was checked against the claimed block conditions. The pair \(S_i,L_i\) forces containment in a disjoint product with one free bit. The pair \(L_{i-1},S_i\) forces containment in the one-coordinate overlap with \(a=i,\ c=5-i,\ m=p+2a,\ d=q+2c\).

For that overlap to beat both adjacent disjoint products would require
\[
\frac{a}{m}\ \ge\ \frac{S(m-1,a-1)}{S(m,a)}\ >\ \frac{c}{d-1},
\qquad
\frac{c}{d}\ \ge\ \frac{S(d-1,c-1)}{S(d,c)}\ >\ \frac{a}{m-1}.
\]
The weak inequalities count the inclusion probability of one coordinate in a uniformly chosen capped subset. The strict inequalities follow by counting the overlap according to the shared bit. Multiplying gives a contradiction.

**Zero- and one-boundary certificate.** There are 1,388 interior profiles. For each fixed \((a,b)\), their multiplicities are \(512,260,92,20\) according as \(a+b=0,1,2,3\), giving the proposed total weight \(W(p+q)\). One boundary profile weighs at most \(P/2\). At \(M=700\), the forward differences, starting at order zero, are
\[
\begin{aligned}
27M^3-W(2M)&:\quad(43463888,288515,1114,2),\\
\binom{M+8}{4}-27M^3&:\quad(1119905745,19152029,136716,546,1).
\end{aligned}
\]
Their positivity certifies \(W(2M)<\binom{M+8}{4}\le P/2\) for every \(M\ge700\).

Of the 244,650 pairs \(1\le p\le q<700\), 3,417 survived the total-weight bound. Restricting to the interior neighbors of each pinned boundary left 1,956 decisions across 1,041 pairs. Equation (1.1) settled all 55 decisions with \(p=1\). The remaining **1,901** have replayable integer upper-bound certificates in turn 6: merge identical open conflict neighborhoods, then cover the resulting vertex weights by conflict cliques. Each clique was checked pairwise and every weight demand was exhausted. A compatible family takes at most one vertex per clique.

The unperturbed degree order certified 1,897 decisions. The four exceptions all had **no boundary**:

| \((p,q)\) | Replay order | Certified upper bound | \(P\) |
|---|---:|---:|---:|
| \((3,3)\) | 5 | 1,674 | 1,682 |
| \((2,4)\) | 13 | 1,759 | 1,760 |
| \((2,3)\) | 15 | 1,299 | 1,300 |
| \((2,2)\) | 478, branch on quotient vertex 1027 | 966 | 968 |

The last bound is sharp: excluding vertex 1027 gives at most 960; including it gives at most 966, including its weight 8. The central split with its two boundary profiles deleted attains 966, and its remaining profiles passed every pair and self check. Restoring those profiles gives the disjoint product of size 968.
