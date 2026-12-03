REPORT:

**No counterexample exists in either tested block.** For the \(S_5\) hook \((2,1,1,1)\), the classical and formal ranks of the deletion stack agree exactly:

| Multilinear block | Source dimension | Rank over \(\mathbb Q\) at \(q=0\) | Rank over \(\mathbb Q(q)\) | Harmonic nullity |
|---|---:|---:|---:|---:|
| Six rows, full hook multiplicity space | 410 | 375 | 375 | 35 |
| Seven rows, row-swap \((12)=-1\) | 966 | 960 | 960 | 6 |

The computation alternated the first four boxes modulo the full five-box alternant and included every nonempty deletion \(S\subseteq B\) with coefficient \(1+q|B\setminus S|\). Row symmetry reduced the stack to pencils \(A+qB\) on highest-weight spaces. On seven rows, the swap restriction was applied to the multilinear row representation, so it permutes deleted labels as well as surviving ones.

**Formal-rank certificate.** After discarding constant row dependencies of \([A\mid B]\), all but four pencils attained their row or column rank bound at \(q=0\). For the four exceptions, exact rational elimination gave rank \(r\) at every integer \(q=0,\ldots,r+1\). Their triples `(row count, row partition, r)` were \((6,(4,2),5)\), \((6,(4,1,1),10)\), \((7,(6,1),10)\), and \((7,(5,2),13)\). Every \((r+1)\)-minor has degree at most \(r+1\) and vanishes at those \(r+2\) points, so it is identically zero. Rank at zero supplies the matching lower bound.

Thus the distinguished fifth column produces no formal multiplicity loss in these tests. This rules out the proposed counterexample in both blocks, not in other components of Conjecture 1.1.
