REPORT:

**The fibre bound is sharp, but this family is not a counterexample for any \(r\) or \(k\).** For every \(1\le k\le r\), concatenate the blocks \(A_i B_i C_i D_i E_i\) for \(i=0,\ldots,k-1\), then close from \(E_{k-1}\) to \(A_0\). No triangle reversal touches an arc of this cycle: in particular, \(A_0\) uses \(A_0\to B_0\), and every \(E\to A\) arc is unchanged. The cycle uses exactly \(k\) distinct vertices from each class. The graph remains \(2r\)-regular because each triangle reversal preserves every degree.

Every nonzero anchor selects the lexicographically first path \(BCDE\); \(A_0\) selects it exactly when the tuple uses \(B_0\). Thus \(F_{A_0,a}=r^3\) for each nonzero \(a\), and \(F_{a,b}=r^4\) for distinct nonzero anchors. The first fibre has no coordinate-disjoint pair because all its tuples use \(B_0\). Summing gives
\[
M=\binom{r-1}{2}r^4+(r-1)r^3.
\]

The exact number of 2-balanced directed cycles, counted up to rotation, is
\[
N_2(r)=\frac{r^2(r-1)^4}{2}
\left(24r^4-52r^3+99r^2-120r+52\right).
\]
The surviving rooted equality-partition counts, indexed by the number \(q=0,\ldots,10\) of nonzero blocks, were
`[0, 3520, 400760, 3887240, 9814460, 9519980, 4246480, 947160, 107555, 5860, 120]`.
Weighting each entry by \((r-1)_q\) and dividing by ten gives the polynomial. Independent vertex-level enumeration gave \(N_2(2)=352\), \(N_2(3)=80{,}856\), and \(N_2(4)=2{,}573{,}856\).

At the first candidate size \(r=4\), the three sharp fibres each have size \(64\), yet the single class order \(ABCDEABCDE\) already contributes \(77{,}760\) cycles. Across the family, \(N_2(r)\sim12r^{10}\). The obstruction is local to particular anchor pairs; it does not refute Conjecture 1.2.
