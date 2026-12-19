REPORT:
The tetrahedron hypothesis is true, and ten extras are necessary. With four copies of each of \(0,e_1,e_2,e_3\) in \(C_5^3\), every ten-term multiset of extras attains all 125 targets as sums of exactly 14 terms.

The exhaustive search used the exact completion test: if \(j\) selected extras have encoded sum \(u\), the four vertex multiplicities must be the least residues of \(t_i-u_i\). A completion exists exactly when those multiplicities sum to \(14-j\). Once a prefix attained the target, every extension retained that representation, so pruning was exact. At nine extras, **220 target–multiset pairs** still missed: four multisets for each of the 35 targets of digit sum 4, one for each of the 80 targets of digit sum 9, and none for the other ten targets. At ten extras, **none missed**.

The minimum indexed count at ten extras is exactly **one**. Take all extras equal to \(0\) and target \(b=0\). A zero sum cannot use any \(e_i\), since its multiplicity would have to be divisible by five but only four copies exist. The fourteen zeros therefore give the unique indexed 14-sum. With nine zero extras there are only thirteen zeros, so \(N_{14}^0=0\).

This rules out a 58-term counterexample in \(C_5^7\) with the stated four independent full-pair differences and quotient tetrahedron: the quotient supplies 14 terms, and four picks from each pair correct the remaining error in their span, giving \(N_{30}>0\). It does not decide the general conjecture.
