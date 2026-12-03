REPORT:

**The tagged Boolean cube is ruled out at \(k=3\).** Every 191-term sequence supported on \(\{0,1\}^3\times C_2^2\) in \(G=C_{32}^3\oplus C_2^2\) has \(N_{96}\ge1\). This is the conjectured threshold: \(D(G)=1+3(31)+2=96\), so \(96+D(G)-1=191\).

The search was exhaustive. Pooling same-tag pairs at each vertex preserves its population and tag parities and can only remove attainable local selections. Thus any avoiding profile would yield a compressed avoider. A profile containing a 32-term zero sum was also safely discarded: any 127 terms contain a zero sum of length 32, 64, or 96 by lifting to \(G\oplus C_{32}\), whose Davenport constant is 127. Apply this outside the reserved 32-sum; if it gives another 32-sum, exactly 127 terms remain, and each possible outcome now completes a 96-sum.

The four-term-unit screen found **1,424** projected witness vectors. Of **57,416** maximal capacity boxes missing them, only **24** could hold 191 terms, forming **4** cube-symmetry orbits. Refining by even local lengths left six maximal joint-box orbits. Tag-XOR tests reduced these to five cases requiring odd local lengths. Their complete projected 96-term vector counts were **1,888, 2,681, 2,130, 2,372, and 3,654**. In each case the exact constraints for avoiding tag XOR zero were **UNSAT**.

The minimum indexed count at length 191 is **exactly one**: take 96 zeros, 31 copies of each of the three order-32 coordinate generators, and one copy of each tag generator. No coordinate or tag can cancel if any generator is selected, so the unique 96-term hit selects all 96 zeros. Deleting one zero gives \(N_{96}=0\) at length 190. Thus the threshold is sharp on this support; the computation does not decide the unrestricted conjecture.
