REPORT:

No counterexample. In the proposed \(A_9\) family, summing over the full coefficient fibers produced neither a midpoint deficit nor a positive valley. The three-route mechanism looks unpromising; the evidence favors seed independence but does not prove it.

With the six other factors squarefree, I tested all **1,920** combinations of a target cluster and a route-power triple from \(\{1,2,4,8\}^3\) that was not constant. Of 113,384 sampled full rows, 87,773 combined multiple core heights at the same Laurent exponent. All 527,275 interior positions passed. Independently, coefficient-filtered Ptolemy multiplication checked every row in 97 selected wing fibers across all 32 clusters: **376,518 nonempty rows, 1,923,724 positive-neighbor triples, no failures**. The smallest ratio \(a_q^2/(a_{q-1}a_{q+1})\) in that pass was exactly
\[
\frac{1308057833086591279688}{1054999954561327774725}>1.
\]

Two results go beyond sampling:

- With peripheral diagonals \(13,46,79,(0,10)\), **every Laurent slice passed** for either central diagonal and every route-power triple in \(\{1,\ldots,8\}^3\). All 3,986,304 nonempty conditional core-height sequences were interval-supported and log-concave. Fixing three side exponents multiplies such a sequence by three binomial weights; restoring the fourth is a binomial convolution.
- With central diagonal \((4,10)\), all 16 peripheral choices passed for **arbitrary positive route powers** on the rows with \(0\le K_1,K_3\le2\). Here \(K_i\) counts left endpoint projections in wing \(i\), numbered from zero. Truncated Ptolemy multiplication expressed each coefficient in the binomial basis of the three powers. Nonnegative mixed forward differences certified all 321,064 midpoint comparisons, and support was checked separately.

There is also an all-powers obstruction to **internal zeros** in these 32 clusters. At fixed wing exponents, the incoming left-projection demands can be met using simultaneous maxima for the outgoing and central left counts. Expanding \(p_{39}^j=(p_{03}p_{69}+p_{36}p_{09})^j/p_{06}^j\) then fills the entire feasible core-height interval. After imposing a Laurent row, the bounds are integer affine inequalities in the row index \(q\) and core height \(h\), with \(h\)-coefficient only \(0,\pm1\). Eliminating integer \(h\) therefore leaves interval support in \(q\). Independent Ptolemy support multiplication agreed on all **39,717,776** tested demand-table entries. This excludes holes, not positive valleys.

A reproducible passing row is given by
\[
M=p_{14}p_{47}p_{7,10}p_{1,10}^{\,2}p_{17}^{\,4}p_{13}p_{46}p_{79}p_{0,10}.
\]
In the stated seed order, at \((q,-1,-3,2,3,-8,-3,-5,-3)\), its **full** row is \(450\binom{9}{q+6}\) for \(-6\le q\le3\), zero elsewhere. Direct Ptolemy multiplication and the independent core-height sum gave the same row.
