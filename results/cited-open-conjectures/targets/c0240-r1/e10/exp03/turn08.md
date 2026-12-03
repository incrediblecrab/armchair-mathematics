REPORT:

No counterexample. For the proposed \(D\subset\mathbb Z/27\), the exact maximum is **1,024 families’ members**, even without requiring the anchor or any symmetry. The maximum density is therefore \(1{,}024/2^{27}=2^{-17}=2^{-|B|}\).

The anchor \(\{0,9,18\}\) has host shifts \(0,9,18\). Of the 2,888 omissions compatible with it, exactly 146 lie in at least three hosts. The exact optimum among those 146 is **75**: all 75 eligible omissions in \(D\) are mutually compatible, and the 146 partition into 8 singletons, 63 pairs and 4 triples within which no two omissions are compatible. Thus at most \(8+63+4=75\) can be selected. This independently confirms the weighted bipartite computation.

A short certificate gives the **unrestricted** maximum. Set \(v=(1,26,2,4,25,8,13,14,16)\). For \(0\le j<9\), assign residues \(3j,3j+1,3j+2\) the ten-bit columns \(v_j,\ 32v_j,\ v_j\mathbin{\mathrm{XOR}}32v_j\), respectively. On **each of the 27 translates** of \(D\), the 1,024 subsets gave exactly 1,024 distinct column XORs. Any two compatible omissions lie in a common translate, so distinct omissions in a compatible family must have different XORs. This proves the upper bound; all subsets of \(D\) attain it.

The four-run extension also produced no win. For ten-point complements consisting of four maximal runs of lengths \(3,3,2,2\) along a common step, the computation excluded a strict win **at any cyclic order for families containing an omission with exactly three distinct hosts**. At ranks zero through three of the pair-difference equality system, the largest filtered pool among cases needing explicit triple enumeration was 788. At rank four, the reduced order divides a nonzero determinant of magnitude at most 96. Of 3,621,320 normalized parameter tuples checked at the resulting orders, only 11 needed more than counting; binary certificates settled all 11.

The tested three-host-anchor route is therefore ruled out for these targets. The computation does not exclude families with no such anchor for the four-run class, or settle the general conjecture.
