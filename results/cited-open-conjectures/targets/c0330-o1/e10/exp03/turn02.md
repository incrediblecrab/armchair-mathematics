REPORT:

**The higher-\(t\) set difference is empty.** The exact computation found 125 scalar tuples across 25 distinct \((k,m,t,d)\) rows with \(m>k\). Every tuple meets a logged exclusion: 79 meet the exchange ledger, 24 the three-cover score bound, 14 the maximum-column screen, and 8 the tight outsider-repair obstruction. No counterexample was found. This rules out an omitted integer tuple as a search target, conditional on the logged structural bounds; it does not prove the conjecture.

**Tail certificate.** At \(R=2t+1\), the root bound and \(d\ge R\) give \((t-2)(t-3)\le8-2c\le6\), hence \(t\le5\). Otherwise the exact root bound is
\[
(t-2)(d-t-3)\le6-2c.
\]
For \(t\ge7\), put \(j=d-t\). Then \(j\le3\), while the outsider inequality \((m-k)(j-k+2)\ge2(c-1)\) gives \(j\ge k-2\). This eliminates \(k\ge6\). The remaining cases are exhaustive:

- \(k=3\): for \(j=1,2\), the outsider inequality fails by \(2t,2\), respectively. For \(j=3\), the root bound requires \(c\le3\), but \(c=t+2\). This eliminates the infinite family in the notes: the coarse cutoff loses the decisive \(c\)-term.
- \(k=4\): for \(j=2,3\), the outsider inequality fails by \(2t-2,2\), respectively.
- \(k=5\): only \(j=3\) remains. The outsider inequality requires \(c\le1\), but \(c=\lfloor(2t+8)/6\rfloor\ge3\).

**Finite map.** For \(t=3,4,5,6\), the respective inclusive \(d\)-caps were \(13,11,11,10\). In the table, \(d:R\) gives all surviving integer values, without assuming that a graph realizing them exists. Each tuple is recovered by \(m=d+t+1\) and \(D^*=\binom{m-1}{2}+c\); on these rows \(c=2\) for \(k=5\) and \(c=1\) otherwise.

| \(k\) | \(t\) | \(d:R\) | Exclusion |
|---|---:|---|---|
| 5 | 3 | \(7,8:[0,6]\) | Exchange ledger |
| 5, 6 | 4 | \(8:[0,8]\) | Exchange ledger |
| 6, 7 | 4 | \(9:[0,9];\quad 10,11:\{9\}\) | Exchange ledger |
| 6 | 5 | \(9:[0,9]\) | Exchange ledger |
| 6, 7 | 5 | \(11:\{11\}\) | Exchange ledger |
| 6 | 6 | \(10:[0,10]\) | Exchange ledger |
| 6 | 3 | \(7:[0,7]\) | Tight outsider repair at \(m=11,\ D^*=46\) |
| 6 | 3 | \(8,9,10:[0,7];\quad 11,12,13:\{7\}\) | Three-cover score for \(R\le5\); maximum-column screen for \(R\ge6\) |
| 7 | 3 | \(10:[0,7];\quad 11,12,13:\{7\}\) | Same split |

The separate \(m=k\) case does not require division by \(m-k\): a spanning repaired copy has \(s\) centers isolated in \(F-e\), and restoring \(e\) touches at most two of them. Thus \(F\) already had at least \(s-2\) isolates, contrary to the isolate-free reduction.
