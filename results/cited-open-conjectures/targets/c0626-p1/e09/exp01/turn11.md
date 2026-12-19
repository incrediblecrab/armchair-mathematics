REPORT:

Every length-29 cap-supported sequence in \(C_3^7\) with exactly eleven odd multiplicities has a 15-term zero sum. The exact minimum indexed count is **\(N_{15}=1\)**. This rules out the proposed counterexample family, not a counterexample to the conjecture elsewhere.

The exhaustive search wrote \(S=U^2W\), with nine indexed pairs and eleven distinct singletons. After the cap, core-zero, disjoint-block and transfer tests, the numbers of paired-core orbits remaining in affine dimensions \(3,4,5,6,7\) were respectively **1, 15, 72, 38, 8**; none remained below dimension three. An independent enumeration with the affine basis kept marked recovered exactly the same cores. For each core, all indexed layer counts were cross-checked over its \(3^9\) pair occupancies, weighting each occupancy by \(2^{\#\text{ pairs used once}}\).

- **Dimensions 3–4:** Every remaining core had full layers at lengths \(12,9,6\) in dimension four, and at every length \(4\) through \(14\) in dimension three. A nonempty quotient zero sum of a matching singleton size therefore completed to 15.
- **Dimension 5:** All \(72\cdot1{,}843\) core–quotient-profile cases failed the layer bounds.
- **Dimension 6:** Forty normalized cases passed the strengthened cardinality bounds. All forty failed the first subset-splitting test: a required singleton sum had too few decompositions into sums of complementary subprofiles.
- **Dimension 7:** Of 557 normalized core–total-sum cases, 21 survived the singleton and preliminary pair tests. None retained eleven mutually compatible singletons after the complementary four- and five-subset tests on the nine points left by a marked pair.

No avoidance candidate remained for the compulsory 14-term pair test; the exclusion does not depend on the earlier nine-odd result.

**Sharp certificate.** In the standard basis take
\[
S=0^{[15]}e_1^{[2]}e_2^{[2]}\prod_{i=3}^{7}e_i(e_i+e_1).
\]
Its support lies in the binary cube and is a cap. It has length 29 and exactly eleven odd multiplicities. In each coordinate \(i=3,\ldots,7\), only two terms contribute, both with value \(1\), so a zero sum can use neither. Coordinates 1 and 2 then exclude the remaining nonzero terms the same way. The unique indexed 15-zero takes all fifteen zeros. The exact sum over all 2,048 singleton subsets likewise had a single contribution of weight one.
