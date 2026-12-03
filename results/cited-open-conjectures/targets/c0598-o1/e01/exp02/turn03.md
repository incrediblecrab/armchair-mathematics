REPORT: The rank-three overlap hypothesis is ruled out for every \(q\ge24\). All \(2^{22}=4{,}194{,}304\) admissible masks have either \(T=0\) or an explicit induced \(P_6\). None gives a counterexample.

Let \(F\) record which **single** coordinate equalities are nonedges. Inversion symmetry gives six bits, indexed by \(11,12,13,22,23,33\). For **19 of the 64** choices of \(F\), some \(f_i=0\). Three cops on disjoint triples then have exactly \(6f_1f_2f_3=0\) safe robber starts: a safe robber would have to use one symbol from each cop, with all three single equalities rejected. Thus \(T=0\) without any game iteration.

For the other **45 choices**, three path certificates suffice. Each word below is an ordered triple; read the six words from left to right. Coordinate positions may be permuted simultaneously in all six words.

| Single equalities required to be nonedges | Single equalities required to be edges | Induced \(P_6\) in path order |
|---|---|---|
| \(11,22,33\) | none | `ebd afg cbh efi abj cfd` |
| \(13,22\) | none | `cbd afg ebh ifc jba dfe` |
| \(12,13\) | \(22,33\) | `ade cge fah bac dfc efb` |

Checking all 15 vertex pairs in each row gives exactly the five consecutive edges. No pair shares more than one symbol, so **none of the 16 higher-overlap mask bits can invalidate a certificate**. Under coordinate permutations the rows cover 8, 30, and 7 previously uncovered choices of \(F\), respectively. The first two rows certify \(a_{10}>0\); the third certifies \(a_8>0\).

Thus every mask that allows even one safe start against the disjoint three-cop placement already contains \(P_6\). For \(k\ge7\), four disjoint cop triples dominate, giving \(c(G)\le4\le k-3\); \(k=5\) is covered by the known theorem. This eliminates the proposed family in the tested range, not the general conjecture.
