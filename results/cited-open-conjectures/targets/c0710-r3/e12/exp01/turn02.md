REPORT:

**The twelve-coordinate hypothesis holds.** Combined with the previously audited reconstruction, it gives an exact maximum of **16** at \(N=100\) over primitive progressions with \(r=\omega_{\rm odd}(|q|)+\mathbf1_{16\mid q}\le12\), with no height restriction. No counterexample was found; unrestricted \(Q(100)\) remains unresolved.

Suppose 17 words avoid disjoint or nested disagreement supports. Projection onto a pair’s disagreement coordinates must be injective; projection onto its agreement coordinates permits only that pair to collide. Thus every distance is \(5,6,7,\) or \(8\). For a distance-eight edge, all 16 patterns on its four agreement coordinates occur, with only the edge’s pattern repeated. The row with the complementary pattern has distances summing to 16 from the endpoints, so both distances are eight.

On each of these three edges, the repeated pattern supplies the global majority bit in every agreement coordinate. The triangle’s three minority supports therefore partition the 12 coordinates into four-element blocks. Another weight-four row could meet each block in at most one coordinate by minimum distance five, which is impossible. Exact enumeration confirmed this for all **70** normalized choices of the third row. Since every distance-eight edge belongs to such a triangle, there are at most three such edges.

For the sign Gram matrix, rank at most 12 gives \(\operatorname{tr}(G^2)\ge204^2/12=3468\). Only opposite weight parities can give distances five or seven, accounting for at most \(8\cdot9\) unordered pairs. Distance six contributes zero. Hence
\[
\operatorname{tr}(G^2)\le17\cdot144+2(8\cdot9)\cdot4+2\cdot3\cdot16=3120,
\]
a contradiction by **348**.

The reconstruction covers equality as well as strict nesting. Disjoint supports use two root differences; for \(C\subseteq B\), the \(B\)-pair’s sum covers \(B\) and the \(C\)-pair’s difference covers \(C^c\). Exact mask enumeration checked all \(3^{12}=531441\) ordered cases of each rule, including all \(4096\) nested equalities. This covers every odd prime-power factor; at \(2^t\) the sign covers \(2^{t-1}\) for \(t\ge4\), and for \(1\le t\le3\) both chosen quantities are even. Thus \(s=2uw/|q|\) is integral and lies in the audited range \(1\le s\le396\). The reconstruction polynomial can be identically zero only for the same start and gap, excluded by distinctness of the pairs.

The bound is attained: \(1+24i\) is square for exactly \(i=0,1,2,5,7,12,15,22,26,35,40,51,57,70,77,92\) in the 100-term window.
