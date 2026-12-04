REPORT:

**No counterexample exists in this deletion family.** Every planar remnant tested satisfies \(\alpha(G)\ge 5>3(13)/8\) and \(\chi_f(G)\le 8/3\). Four inclusion-maximal isomorphism classes attain \(\chi_f=8/3\); all four require two extra edge deletions.

The endpoint pairs \(\{1,5\}\) and \(\{1,12\}\) gave 8 and 11 perfect matchings, respectively, and 15 base graphs up to isomorphism. The search found 146 globally inclusion-maximal planar classes: 3 with zero extra deletions, 35 with one, and 108 with two. Their exact LP optima were:

| \(M=1/\chi_f(G)\) | \(3/8\) | \(5/13\) | \(2/5\) | \(3/7\) | \(1/2\) |
|---|---:|---:|---:|---:|---:|
| Classes | 4 | 1 | 132 | 4 | 5 |

Each optimum was certified in both directions: integer vertex weights were checked against all independent sets among the 8192 masks, and an integer multiset of independent sets attained the same minimum vertex marginal. Every omitted planar remnant is a subgraph of a retained one, so it inherits the latter’s distribution.

**A sharp remnant.** From the stated circulant delete \(01,05\), the matching \(\{(2,10),(3,8),(4,9),(6,7),(11,12)\}\), and then \((1,2),(8,9)\). This graph has \(\alpha=6\), but the eight vertices in cyclic order \(5,4,3,11,6,1,9,10\) carry a tighter obstruction. The chords \(5\!-\!6\) and \(11\!-\!10\) each rule out one of the cycle’s two independent four-sets. Thus unit weights on these eight vertices and zero elsewhere have maximum independent weight 3, forcing \(\chi_f\ge 8/3\).

For the matching upper certificate, sample uniformly from these eight rows, counting the last row twice as indicated:
\[
\{0,1,3,5,7\},\quad \{0,4,6,9\},\quad \{0,2,4,6,10\},\quad
\{1,3,7,10\},\quad \{1,4,7,11\},\quad \{3,6,8,10,12\},\quad
\{2,5,8,9,11,12\}\;(\times 2).
\]
Every row is independent and every vertex occurs exactly three times. The nonuniform obstruction therefore reaches the conjectured threshold but does not cross it. This rules out the specified family, not the general conjecture, and does not test its historical attribution.
