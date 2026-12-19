REPORT:

**No counterexample: the proposed \(s=10\) extension is impossible.** After pinning mobile row orbit 1, each of orbits 2 and 3 has 144 candidates compatible with the pin, but none of the \(144^2=20{,}736\) pairs is compatible with each other. A full extension would have to contain such a pair.

Index the core rows and columns by \(1,\ldots,7\), with \((i,j)\) supported when their three-bit dot product is odd. Up to row and column sign flips, exactly one core satisfies \(W_0W_0^\top=4I\): its negative-entry mask is **241355904**, with bit 0 denoting the first supported cell in row-major order. All 48 directed difference assignments for orbit 1 are equivalent under core relabelings, sign normalization, and a common change of generator of \(C_7\). The representative has negative-minus-positive differences \((1,2,3)\) in cells \((2,4,6)\), respectively.

For each of orbits 2 and 3, direct enumeration tested \(48\cdot7^6=5{,}647{,}152\) seeds modulo row translation. For the 144 survivors on each side, an independent integer dot-product check tested all seven relative shifts. Of the 20,736 pairs, **20** had support overlap two at every shift, **2** had signed inner product zero at every shift, and **0** met both requirements at every shift. No pair met both at more than five shifts.

This excludes the seven-cycle Fano-core construction only. It is consistent with Payne’s conjecture, not a proof of it.
