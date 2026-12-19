REPORT:

**No realized counterexample was found.** The evidence favors the endpoint conjecture. In particular, if the Q-polynomial ordering starts at \(E(\theta_1)\), a strict interior maximum is impossible through diameter \(10\). At diameter \(11\), it is also impossible for every integral Leonard parameter \(\beta>2\), with no valency bound. This does not settle the conjecture for all distance-regular graphs.

**Exact failure test.** Put \(n=d-2\), \(t=g_2=(\theta_1+1)/b_1\), and define \(p_{-1}=-1,\ p_0=0,\ p_1=1,\ p_{j+1}=\beta p_j-p_{j-1}\). Then \(g_i=p_{i-1}t-p_{i-2}\). For \(\beta>2\), the one-turn property makes a strict drop from \(R_{d-2}\) to \(R_{d-1}\) necessary and sufficient for an interior score to beat both endpoints. Its exact threshold is
\[
t>T=
\frac{n^2p_{n-1}-(2n+1)\sum_{j=0}^{n-1}p_{j-1}}
     {n^2p_n-(2n+1)\sum_{j=0}^{n-1}p_j},
\]
with positive denominator.

A further necessary condition from the graph is **\(g_d^2\le 1+t\)**. Indeed, relative to an edge one can find vertices of opposite distance types \((d,d-1)\) and \((d-1,d)\) at mutual distance at most two: if a step between opposite types is unavailable, a vertex of type \((d,d)\) has equally many neighbors of each type, by the two \(c_d\) counts. Cauchy–Schwarz on the corresponding embedding chords gives the bound. For each \(5\le d\le10\), exact polynomial root isolation gave \(g_d(T)^2>1+T\) throughout \(\beta>2\); increasing \(t\) only worsens the violation. At \(d=11\), the bound leaves just \(\beta=3\) among integers. There \(T=13679/35796\): terminal divisibility and the chord bound left **11,079** reduced fractions \(t\), simultaneous intersection-number integrality left **55** lattices, and multiplicity and \(c_2\ge1\) bounds left **zero** arrays. Here \(c_2\) is the shell-two backward intersection number.

**Realized growing-term check.** The bipartite double of the Higman–Sims graph has array \(\{22,21,16,6,1;1,6,16,21,22\}\). Shell-weighted Schur products give the Q-path in decreasing adjacency-eigenvalue order, so its first nontrivial idempotent is indeed at \(\theta_1=8\). The array gives
\[
\beta=3,\qquad g=(1,3/7,2/7,3/7,1),\qquad
t=3/7<27/44=T.
\]
The gaps turn upward, but the scores still rise: \((R_3,R_4,R_5)=(21/4,112/15,175/22)\). Thus a growing exponential term alone is not evidence of failure.

The Q-first exclusions also covered bipartite and antipodal graphs, and, for rational \(\beta>2\), all valencies \(k\le4096\) or first multiplicities \(m_1<k\). Formal reversals do occur beyond the small-diameter bound: the formal dual of the split dual polar graph at \(q=2,d=13\) has unnormalized gaps \(H_i=2^{13-i}+2^{i-1}\) and strict-drop margin \(11^2H_{12}-23\sum_{i=1}^{11}H_i=12645>0\). But its last two proposed adjacency eigenvalues are rational and differ by \(2798251/2048\); rational eigenvalues of an integer adjacency matrix must be integers. **This rules out the formal dual, rather than producing a counterexample.**
