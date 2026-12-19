REPORT:
**The degree-three hypothesis is ruled out.** At \((\nu,k)=(26,7)\), no complement \(H\) with \(\Delta(H)\le9\) and \(d_H(w)=3\) can support deletion witnesses for all 22 edges incident to \(w\) in \(G\). This excludes the proposed family, not counterexamples to the conjecture in general.

For a matchable 12-set that loses all perfect matchings when \(wv\) is deleted, take a Tutte barrier of size \(t\) after deletion. Restoring \(wv\) must join two distinct odd components and reduce their count from \(t+2\) to \(t\). Absorb any even components into \(w\)’s shore. Every vertex of the other shores except \(v\) lies in \(A=N_H(w)\). Enumerating the odd shore sizes subject to \(\Delta(H)\le9\) gives just four possibilities:

| Barrier size | Size of \(w\)’s shore | Other shore sizes, \(v\)’s first |
|---:|---:|:---|
| 0 | 9 | 3 |
| 1 | 7 | 1, 3 |
| 2 | 7 | 1, 1, 1 |
| 3 | 5 | 1, 1, 1, 1 |

Of **12,486,240** labelled choices of \(H[A]\) and outside-type multiplicities, **186,462** satisfied the degree budgets on \(A\). For each occupied type \(v\), I required a row with the prescribed cross-shore adjacencies and enough possible common \(H\)-neighbors to fill \(w\)’s shore without exceeding \(d_H(v)\le9\). **Exactly one profile survived:** \(H[A]\) is empty, 14 outside vertices see none of \(A\), and eight see all of \(A\).

The joint contradiction is exact. For each of the 14 vertices \(v\) seeing none of \(A\), only the \(9+3\) split is possible: every other row requires \(v\) to see at least two vertices of \(A\) in \(H\). The 3-shore is therefore \(v,a,b\) for two vertices \(a,b\in A\). The eight vertices accompanying \(w\) must all see both \(a\) and \(b\) in \(H\), so they are exactly the eight vertices seeing all of \(A\). Each must also see \(v\). Thus each of those eight has \(H\)-degree at least \(3+14=17>9\). **Zero profiles survive jointly**, before any 12-set versus 14-set matching test is needed.
