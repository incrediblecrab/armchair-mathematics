REPORT:

**The 13-row hypothesis is true, and it excludes the entire eight-odd-prime tier at \(N=57\).** No counterexample to \(Q(N)=Q(N;24,1)\) was found.

The SAT negation allowed repeated rows. After adding exact counting cuts, its refutation was independently checked by reverse unit propagation (92 additions, including the empty clause). The contradiction has two cases, using Hamming distance minimized over sign reversal:

- If some pair has distance at most two, orient it to agree on seven columns. To avoid a disjoint collision, the other eleven rows must have pairwise distances three or four on those columns. Translate one to zero and orient the other ten to weight three. Their supports must intersect pairwise in exactly one column. They would therefore use \(10\binom32=30\) distinct column pairs, but only \(\binom72=21\) exist.
- Otherwise all pair distances are three or four. No three rows can collide on five columns: after orientation, their remaining four bits cannot have all three pairwise distances at least three. Thus each five-column projection can contain at most one colliding pair. If \(t\) of the 78 pairs have distance three, counting collisions gives \(6t+(78-t)\le126\), so \(t\le9\). But for the \(13\times9\) sign matrix \(X\), the column diagonal gives \(\operatorname{tr}((X^\top X)^2)\ge9\cdot13^2\); counting by row pairs gives the same trace as \(13\cdot9^2+2(9t+78-t)\), forcing \(t\ge20\).

For the arithmetic application, the complementary four columns have only eight antipodal classes, so they too force two disjoint colliding pairs among thirteen rows. Since \(D_SD_{S^c}=G\), the larger divisor \(D\) satisfies \(D^2\ge G\) and divides a root sum or difference in each of two disjoint pairs.

The exact pair-test replay covered 166,320 ordered gap/offset triples and 296 unequal coprime factor ratios, as well as equal factors. It produced 344,983 anchor/window combinations. **Exactly 71 attained 12 squares; none attained 13.** A maximum witness is \((N,q,a)=(57,24,1)\), with square indices \(0,1,2,5,7,12,15,22,26,35,40,51\).

Thus the reduction succeeds without any size cutoff on the eight odd prime powers. Combined with the earlier reported exclusions, a winner at \(N=57\) would need at least nine distinct odd prime factors in its normalized \(G\); the unrestricted case remains open.
