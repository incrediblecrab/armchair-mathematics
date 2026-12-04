REPORT:

**No counterexample was found.** The maximum gain over the pivot star was exactly **zero** in every tested case, allowing the empty modification. Nonempty modifications sometimes tied the star, but none beat density \(2^{-|B|}\).

| Designated witnesses | Search scope | Cases after symmetry reduction |
|---|---|---:|
| Pivot + five satellites; require three | \(6\le n\le14\), all satellite placements | 429,641 |
| Pivot + seven satellites; require a Fano line | \(8\le n\le14\), all placements and all 30 Fano designs | 15,110,640 |
| Fourteen shifts, \(m=2\) | Five or seven satellites anywhere among the 13 nonpivot shifts | 12,294,711 |
| Fourteen shifts, \(m=3\) | Five or seven satellites in the opposite row | 864,501 |
| Fourteen shifts, \(m=4\) | Five or seven satellites in the opposite row | 81,686,649 |

Each row covered every \(B\) with \(4\le |B|<n\) up to the symmetries used. The calculation counted exact signatures by superset inversion and optimized \(w(X)-w(N(X))\), counting each shared deletion once. The distinction between an intersecting rule and its search envelope mattered: for \(m=4\), the relaxed rule “at least three of seven” gave positive gain for 14 orbit representatives, but **none** retained positive gain under any of the 21 five-satellite or 30 Fano rules.

**An explicit tie shows how close the method came.** In \(\mathbb Z/14\), take \(B=\{0,1,2,4,6,8,10,12\}\). For \(j\in\mathbb Z/7\), let \(t_j\) be the unique odd residue congruent to \(j\bmod 7\). Take all sets containing \(B+t_j\) for every \(j\) on at least one line \(i+\{0,1,3\}\pmod 7\). Any two lines meet, so any two members share a translate. Each \(B+t_j\) consists of all odd residues plus the even point \(1+t_j\). The exact counts of members with \(3,4,5,6,7\) even points are respectively \(7,28,21,7,1\), totaling **64**. Only the full group also belongs to the pivot star: the modification adds **63** sets and deletes **63**, leaving density \(64/2^{14}=2^{-8}\).

The evidence is against this pivot-star modification as a route to a counterexample. It is consistent with the conjecture, not a proof of it.
