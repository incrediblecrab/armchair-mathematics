REPORT:

**No counterexample. The two-weight signed-circuit hypothesis is dead:** every sequence in the specified family has \(N_D(S)>0\) at length \(2D-1\). This is consistent with the conjecture, but does not establish it for other sequences or groups.

For each diagonal net \(t=c-e\), I combined the axis lengths satisfying \(a_i-b_i\equiv-v_it\pmod p\) and tested whether they sum to \(D-c-e\). For the indexed counts, each choice received its binomial multiplicity. No tested tuple had \(N_D=0\).

| \(p,m\) | Ordered parameter tuples tested | Minimum indexed \(N_D\), where computed |
|---|---:|---:|
| \(5,2\) | 119,520 | 414,968,996,287,230 |
| \(5,3\) | 118,472 | 190,641,917,376,276,221,395,743 |
| \(5,4\) | 120,376 | Existence only |
| \(7,2\) | 1,568,336 | Existence only for the full range |

For \(p=5,m=2\), **115,352** tuples already had a 45-term zero sum using no diagonal, and only **568** required a nonzero diagonal net modulo 5. One exact minimizer is
\[
S=\prod_{i=1}^{10}(-e_i)^{[7]}\cdot e_{11}^{[5]}\cdot(-e_{11})^{[7]}\cdot v^{[7]},
\qquad v=(1,\ldots,1,3)\in C_5^{11}.
\]
It has length 89 and \(N_{45}=414{,}968{,}996{,}287{,}230\). The separate all-rank computation for \(p=5,7,11\) also left no cases open: each infinite progression of class sizes admitted a base witness extendible at the same diagonal residue.

**Why larger primes do not rescue the construction.** The multiplicity witnesses checked computationally give a general argument. Write \(M=r+1\) for the number of signed directions, including the diagonal, and \(k=D/p=m(p-1)+1\), which is odd.

1. **Some capacity is at least \(p\).** Set aside all \(b\) disjoint blocks of \(p\) identical terms. For the residual capacities \(x_i,y_i<p\), let \(P=\sum_i\min(x_i,y_i)\) count available opposite pairs and \(Q=\sum_i(p-1-\max(x_i,y_i))\). The total length gives
   \[
   P=(k-b-1)p+1+Q.
   \]
   If \(b\ge k\), take \(k\) blocks. Otherwise take \(b\) blocks for odd \(b\), or \(b-1\) for even \(b\), and fill with pairs. The identity guarantees enough pairs except possibly when \(b=k-1\) and \(P<p\). Then \(Q=P-1\le p-2\). At most \(2Q\) blocks lie on directions with both residuals below \(p-1\). Since \(b\ge2p-2\) and each original capacity is at most \(2p-2\), at least two distinct block directions have opposite residual \(p-1\). As \(P>0\), choose one with a residual pair elsewhere. Restoring its block makes \(p-1\) pairs available there; together with the outside pair and the other \(k-2\) blocks, this gives exactly \(kp\) terms.

2. **Every capacity is below \(p\).** The deficits \(\delta_i=2(p-1)-x_i-y_i\) sum to \(2p-3\). Thus at most one interval \([-y_i,x_i]\) fails to represent every residue, and even that interval contains \(1\) or \(-1\). Choose a nonzero multiple of the circuit relation \((-v_1,\ldots,-v_r,1)\) representable there. Start with centered signed representatives on every direction. At most three need replacing by their alternative representative, since each failure costs at least \((p+1)/2\) deficit. A fully stocked direction exists, so one further replacement, if needed, makes the sum \(\mu\) of absolute representatives have the parity of \(D\). Now \(\mu\le(M+4)(p-1)/2\). Adding opposite pairs attains every length of that parity from \(\mu\) to at least
   \[
   2M(p-1)-\mu-2\sum_i\delta_i:
   \]
   at fixed signed difference, each missing copy costs at most one pair relative to full capacities. Since \(M=mp+2\ge12\), the lower endpoint is at most \(D\) and the upper bound on attainable length just guaranteed is at least \(D\). Hence \(D\) is attained without changing the zero sum.
