REPORT:

**No counterexample: the missed-vertex hypothesis is ruled out.** On \(C_{16}\), the full SAT instance was **UNSAT** (176 variables, 7,054 clauses). Even after dropping all 64 clauses that forbid independent 7-sets, the instance was still **UNSAT**: every admissible chord matching leaves at least one of the 126 independent 6-sets through vertex 0 intact. Thus the proposed weight has an independent set of weight at least \(7>51/8\), rather than at most 6.

Tightness alone was **SAT**. Add inside chords \((0,12),(2,11),(5,9)\) and outside chords \((1,13),(3,10),(4,8)\). Exact enumeration gives \(\alpha=6\), with 28 maximum independent sets containing 0; one is \(\{0,2,4,6,9,13\}\).

The independence theorem explains why this mechanism fails at every order. If \(\alpha(G)=3n/8=k\), deleting \(v\) and its neighbors leaves at least \(n-4\) vertices in the same graph class. Hence \(\alpha(G-N[v])\ge\lceil 3(n-4)/8\rceil=k-1\). Adding \(v\) gives a maximum independent set containing it. This rules out a missed vertex, but does not show that one distribution covers all vertices with probability \(3/8\).
