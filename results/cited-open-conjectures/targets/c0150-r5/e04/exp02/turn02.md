REPORT:
**No counterexample in the prescribed range.** For \(4\le b\le6\) and \(4\le s\le12\), the 74,880 sorted tuples produced 2,630 nonsingleton buckets matching all three power sums. Every one of the **2,874 within-bucket pairs** had unequal stable principal specializations.

The differences appeared early. For 147 pairs, the coefficients differed at the smaller of the two minimum coloring weights; for the other 2,727, they differed exactly one weight later. I computed exact integer coefficients by conditioning on the root color and multiplying the cached branch sums with that color excluded at each hub. Each extended arm contributes weight at least one, so with \(m=\sum_i a_i\), I factored out \(q^m\) and computed through weight \(m+b+4\).

The 71-vertex seed agreed at \(q^{26}\) with coefficient 1, then differed at \(q^{27}\): **2238 versus 1586** in the stated order. The latest first difference occurred at \(q^{64}\): for \(b=6,\ s=12\), the 136-vertex trees with tuples \((7,9,9,10,10,12)\) and \((8,8,8,11,11,11)\) had coefficients **7411 versus 7026**. Matching three power sums did not produce sustained coefficient agreement in this search; Conjecture 2.11 remains open.
