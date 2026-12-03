REPORT: The proposed \(A_9\) extreme test gives no counterexample. At the specified midpoint, the exact bound is \(C^2-LR\ge 1{,}071{,}630{,}000\) for **every** simultaneously exposed vertex triple and all independent nonnegative integer powers \(t_1,t_2,t_3\). This includes \(t_i=m^{\lambda_i}\) at every positive integer \(m\).

Ptolemy expansion gave \(7,9,10\) terms in \(P_1,P_2,P_3\), respectively, all with coefficient one. Of the 630 candidate vertex triples, 558 shared their exponent sum with another triple, ruling out simultaneous unique exposure. Each of the remaining 72 had an integer weight certifying strict exposure.

For each such triple \(v\), I computed the full coefficient at \(\alpha_s+\sum_i t_i v_i\) as
\[
A_s(t)=\sum_N\left([x^{\alpha_s}]\,Q\prod_{i=1}^3(x^{-v_i}P_i-1)^{N_i}\right)\prod_{i=1}^3\binom{t_i}{N_i}.
\]
The exposure bounds limited the sum to \(\sum_i N_i\le25\) in every case. Taking mixed forward differences of \(A_0^2-A_{-1}A_{+1}\) gave **179,002 positive binomial-basis coefficients and no negative ones** across the 72 profiles. In every profile the constant coefficient was \(56{,}700^2-37{,}800\cdot56{,}700=1{,}071{,}630{,}000\), yielding the bound above.

Thus neither unequal growth rates nor subleading terms on a tie can produce a midpoint deficit or a valley at these three positions. This rules out the stated hypothesis, not failures elsewhere in the row or in other cluster monomials; seed independence remains open.
