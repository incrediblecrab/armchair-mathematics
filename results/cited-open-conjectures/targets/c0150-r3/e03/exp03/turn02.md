REPORT:
**No counterexample: all 14 distinct swapped pairs agree through \(q^{14}\) and differ at \(q^{15}\).** This rules out the proposed construction in the tested range, not Conjecture 2.11 in general.

Of the 1,820 sorted four-tuples, 11 pairs matched in their first three power sums. Shifts from 7 through 10 and the 140-vertex cutoff retained 34 parameter choices, giving 14 distinct pairs of orders 97–137. I computed the coefficients through weight 24 by conditioning on each vertex’s color and multiplying the contributions of its child branches. Colors \(0,\ldots,24\) suffice exactly: no larger color can occur at those weights.

For the **113-vertex seed**, placing leaf counts \(A=(7,11,14,18)\) on the four long arms and \(B=(8,9,16,17)\) on the four short arms gives **174,274** proper colorings of weight 15. Swapping the tuples gives **174,244**, a difference of **30**.

In every pair, the signed gap at weight 15 was exactly \(\sum_i\binom{A_i}{4}-\sum_i\binom{B_i}{4}\): **6** for six pairs, **24** for four, and **30** for four. Because the first three power sums match, this gap is the fourth-power-sum difference divided by 24 and is unchanged by a common shift. Every pair also split at both \(q=3\) and \(q=9\) modulo \(998244353\).
