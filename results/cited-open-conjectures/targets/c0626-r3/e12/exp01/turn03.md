REPORT:
**Neither profile admits a counterexample.** For every labeling in \(C_9^5\) of the 85 terms with capacities \((8^9,7,6)\) or \((8^8,7^3)\), where superscripts denote repetition, the indexed count satisfies \(F(45,0)\ge 1\).

The exact search used a free rank-five summand of the tagged kernel. If its ternary reduction \(W\) contains a word with digit sum 15, tripling that word gives a kernel word of length 45 using at most six copies per coordinate. Only 3,772 systematic presentations with sorted nonpivot columns avoided this witness, reducing to 27 coordinate-permutation classes.

For each class, the search restored every placement of the reduced capacities: \(27\cdot110=2{,}970\) cases for \((8^9,7,6)\) and \(27\cdot165=4{,}455\) for \((8^8,7^3)\). In **all 7,425 cases**, it found a low word \(b\ne0\) such that every high-digit coset consistent with the length tag yields a legal 45-term usage vector over either \(b\) or \(-b\). Thus no lift survives, and no search over lift matrices is needed.

This rules out both proposed profiles at \(k=\lceil41/9\rceil=5\). It does not settle the conjecture for other profiles or groups.
