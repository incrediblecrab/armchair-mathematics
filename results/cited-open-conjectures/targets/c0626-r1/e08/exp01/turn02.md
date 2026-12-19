REPORT:

**The 40-term profile hypothesis is true.** With site multiplicities at most 10, a missing 20-term target forces at least 31 terms onto one affine line. Already 27 terms on one line guarantee a 22-term zero sum. Thus no capped profile survives both tests, and this branch gives no counterexample to the conjecture about \(\ell(G)\).

**Why a hole forces a heavy line.** Suppose every line contains at most 30 terms. The 40 indexed terms can be partitioned into ten noncollinear quadruples, each on four distinct sites. To see this, use the matroid whose independent sets have distinct sites and are either of size at most three or are noncollinear quadruples. The exchange axiom holds: in particular, a collinear triple can be extended by a point of any noncollinear quadruple outside its line. Every subcollection \(A\) satisfies \(|A|\le10\,\mathrm{rank}(A)\): the site cap handles up to three sites, the line cap handles larger collinear supports, and the total length handles rank four. The matroid partition theorem gives the ten quadruples.

The exact computation certifies that **choosing two terms from each quadruple reaches all 121 targets**. Work in
\[
\mathbb F_{11}[C_{11}^2]=\mathbb F_{11}[X,Y]/(X^{11},Y^{11}),\qquad X=[e_1]-1,\quad Y=[e_2]-1.
\]
For each quadruple take the three pairings and their products \(([a]-[b])([c]-[d])\). Each product is supported on two-term sums. Their degree-two parts had rank two for **all 118** possible fourth sites after normalizing a noncollinear triple to \(0,e_1,e_2\). Rank is invariant under that normalization.

Back in common coordinates, row reduction therefore gives two available leading \(X\)-exponents from \(\{0,1,2\}\) per block. For **all \(3^{10}=59{,}049\)** ordered pivot-pair patterns, the computation found a choice summing to 10. Multiplying the corresponding block elements gives a nonzero multiple of \(X^{10}Y^{10}\): its leading coefficient survives, every other degree-20 monomial vanishes, and all higher degrees vanish. Since \(X^{10}Y^{10}=\sum_{g\in C_{11}^2}[g]\), every target occurs.

**Why the heavy line gives a zero.** Take 27 of its terms and translate the line through zero; translation preserves 22-term zeros. Across all **1,478** multiplicity partitions of 27 into at most eleven parts capped at 10, truncating each part at five retained at least 15 terms. Deal 15 retained terms cyclically, site by site, into five triples. Each triple has three distinct sites. The exact minimum sumset sizes after choosing one point from each successive triple were **3, 5, 7, 9, 11**. Thus five terms can be chosen with sum equal to the total of the 27; deleting them leaves the required 22.

The requested direction sieve alone was not decisive: on the 6,903 normalized \(8^5\) supports, 360 failed all twelve directions. Of those, 108 reached only 99 targets at length 20 and 252 reached all 121. Every one had a 22-term zero; the minimum indexed \(N_{22}\) was **5,086,720**. The partition argument covers arbitrary capped profiles, not just this census.
