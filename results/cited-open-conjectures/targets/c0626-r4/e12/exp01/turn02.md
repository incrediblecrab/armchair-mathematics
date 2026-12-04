REPORT:

**The five-pair hypothesis holds.** Every length-23 sequence in \(G=C_4^3\oplus C_2^2\) with five disjoint equal-parity pairs has \(N_{12}>0\). Exact binary elimination excluded all 9,977 residual marked-basis representatives. This rules out that family, not a counterexample elsewhere in \(G\) or to the general conjecture.

| Residual affine-basis size | Representatives | Insufficient rank | Forced zero sum of length 2, 4, or 10 | Survivors |
|---:|---:|---:|---:|---:|
| 4 | 11 | 11 | 0 | 0 |
| 5 | 770 | 713 | 57 | 0 |
| 6 | 9,196 | 8,893 | 303 | 0 |

**Why the exclusions certify \(N_{12}>0\).** A four-term zero sum already forces a twelve-term one: among 15 remaining terms, \(D(G\oplus C_4)=15\) supplies a zero sum of length 4, 8, or 12 by tagging each term with 1. If it supplies another four, repeat on the remaining 15. Thus the five pair sums must be distinct in an avoider. Translate so their set \(P\subset H=2G\) has sum zero. For all 56 possible five-sets, exact enumeration verified that after normalization \(0\in P\) and \(\Sigma_2(P)=\Sigma_3(P)=H\setminus\{0\}\). Consequently every parity-zero residual row of length 6 or 8 must have actual sum zero: otherwise three or two whole pairs complete it to twelve.

**How the search was exhaustive.** The 13 residual terms can contain at most three further disjoint equal-parity pairs; nine pairs would force a pair-sum collision in the eight-element \(H\). Thus at most three sites repeat, and they extend to an affine basis since any three distinct binary sites are affinely independent. I enumerated sorted basis multiplicities and all subsets of distinct nonbasis sites, represented by odd basis masks of weight 3 or 5, modulo permutations preserving the multiplicities.

For basis terms \(b_i\), each extra term is the sum of its indicated basis terms plus an unknown in \(H\). Selecting extras that use basis index \(i\) exactly \(c_i\) times, then adjoining \(b_i\) whenever \(c_i\) is odd, gives a parity-zero row. Its actual sum is linear over \(\mathbb F_2\): the coefficient of \(2b_i\) is \(\lceil c_i/2\rceil\bmod 2\). Eliminating the length-6 and length-8 equations left **9,617** representatives with possible rank below the required \(r-3\) for the doubled basis differences; doubling can lose at most the two short-coordinate dimensions. In each of the remaining **360**, elimination forced a residual zero sum of length 2, 4, or 10. For lengths 2 and 10, adjoining the whole pair of sum zero gives length 4 or 12. No residual lift survived to require pair restoration.
