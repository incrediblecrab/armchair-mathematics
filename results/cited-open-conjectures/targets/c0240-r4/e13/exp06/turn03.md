REPORT:

**No counterexample.** The unrestricted maximum is exactly \(2^{24}=16,777,216\) for every four-row Fano rectangle tested. This covers all 51 collision tables, and the upper bound below holds for every \(q\) coprime to \(7\) and every \(a\) for which \(0,1,a,a+1\) are distinct. At \((q,a)=(11,4)\), the maximum density is \(2^{24-77}=2^{-53}=2^{-|B|}\).

**Exact upper certificate.** Write \(X=G\setminus S\). Two holes are compatible precisely when their union fits in one translate of \(D\). There are two cases:

- **Every hole occupies at most three rows.** Translate a point of any nonempty hole to the origin. Every other hole must then fit in a block through the origin. At \((11,4)\), deduplicating 228,555 row profiles gave 359 distinct witness masks and exactly **14,421,648** holes on at most three rows in this pool. Across the 51 table representatives, this count ranged from 8,290,815 to 14,421,648. A uniform bound also suffices: there are at most four horizontal shifts through the origin, and the partial row admits 36 subsets across all seven Fano lines (one empty set, seven singletons, 21 pairs, seven triples). Excluding holes with all four rows occupied gives at most \(4(128^3\cdot36-127^3\cdot35)=15,216,268<2^{24}\).
- **Some hole occupies four rows.** Compatibility with that hole confines the entire family to its four rows. Encode a row by the integer with bit \(j\) set for point \(j\). The binary XOR span of \(13,23,35,70\) has size 16; none of its 15 nonzero words is contained in any translate of \(\{0,1,3\}\), as checked against all seven line masks. Repeat each codeword on all four rows. Two distinct holes in the same coset then have a symmetric difference that fits in no block: it needs four rows, none of which can be the partial row. Their union cannot fit either. Thus a compatible family has at most one hole per coset, giving \(2^{28}/16=2^{24}\).

**Equality is nonprincipal.** Take the downward closure of the seven maximal holes
\[
X_i=(\{0,1,a\}\times\mathbb Z/7)\ \cup\ \{(a+1,i)\},\qquad i\in\mathbb Z/7.
\]
For \(i\ne j\), the unique translate of \(\{0,1,3\}\) containing \(i,j\) witnesses the pair; each diagonal has three witnesses. No block contains all seven maximal holes. Their closure has exactly \(2^{21}(1+7)=2^{24}\) members. Thus this construction ties the conjectured density, and no unrestricted family for these rectangles can beat it.
