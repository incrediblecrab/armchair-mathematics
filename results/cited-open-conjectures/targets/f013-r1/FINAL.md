SUCCESS: 1 epochs, 4 sandbox runs.

LOG:
The conjecture is false even with a fixed interior lattice point. The report gives an explicit 19-dimensional counterexample worth independent verification: for a C₂-action, the degree-10 character values are 44 at the identity and −44 at the involution. Thus H*₁₀ is 44 copies of sign, while h*₁₀=44. The full multiplicity lists below certify effectivity in every degree.

The construction is the free sum of the parity-lattice cube and the weighted simplex with weights (1 repeated 9 times, 4 repeated 3 times, 6 repeated 3 times, 10, 13). The key is that the cube's infinity norm is integral on its lattice, so summing by norm separates the cube and simplex counts exactly. If A is the simplex numerator, the involution numerator is (1+6t²+t⁴)A/(1+t). Here A(−1)=0 ensures polynomiality, and the degree-8 coefficient of A/(1+t) is −8. This produces the negative trace needed in degree 10 without spoiling effectivity: the sign multiplicities in degrees 9 and 11 are both 2, rather than −3 as in the earlier 17-dimensional attempt. The earlier hypersimplex and S₃ × C₅ examples lack an interior lattice point and do not resolve this restriction.

No wider parameter search is needed. The shortest independent check is to enumerate the 62 simplex heights, then take the half-sum and half-difference of the two character polynomials. As a cross-check on enumeration, the heights for k and 62−k sum to 17 for 1≤k≤30, since none of their fractional coordinates vanish; k=31 has height 5.
