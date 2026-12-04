REPORT:

I did not prove `answer_P` or `answer_notP`. I obtained two paper bounds using the same concentration witness. For additive symmetric block scores \(U_j=P_j(S_{m_j})\) of degree at most \(d\), I get
\[
I\!\left(\operatorname{sgn}\left(\sum_j U_j-\theta\right)\right)
\le 256d^2\sqrt n.
\]
For disjoint weighted affine squares \(U_j=\lambda_j(b_j+\sum_i a_{ji}x_{ji})^2\), I get \(9793\sqrt n\). Here \(n=\sum_jm_j\); neither bound requires comparable block sizes or coefficient scales. These are informal proofs, not compiled Lean results.

**Common witness.** For independent scores \(U_j\), let \(Q_j(a)\) be the largest mass of \(\sum_{k\ne j}U_k\) in a closed interval of length \(a\). Take independent copies \(U'_j\), independent fair bits \(D_j\in\{0,1\}\), and put \(Y_j=D_j(U_j-U'_j)\). For any positive scales \(a_j\), put \(\rho_j=\Pr(|Y_j|\ge a_j)\). The useful estimate is
\[
\boxed{\quad\sum_j \rho_j Q_j(a_j)^2\le 4.\quad} \tag{1}
\]
In particular, the cost is \(1/\sqrt{\rho_j}\), not \(1/\rho_j\).

To prove it, set \(K_a(z)=(1-|z|/a)_+\). Partition the indices other than \(j\) into \(A,B\), with score sums \(S_A,S_B\). Since \(K_a(v-w)\) is the inner product of the \(L^2\)-normalized indicators of length-\(a\) intervals centered at \(v,w\), independence and Cauchy–Schwarz give
\[
\mathbb E K_a(S_A+S_B-u)
\le \sqrt{\mathbb E K_a(S_A-S'_A)\,\mathbb E K_a(S_B-S'_B)}.
\]
Bound the geometric mean by the arithmetic mean and average over a fair random partition. The result is at most \(\mathbb E K_a(\sum_{k\ne j}Y_k)\). Since \(K_a\ge1/2\) on \([-a/2,a/2]\) and vanishes outside \((-a,a)\),
\[
Q_j(a)\le 2\Pr\!\left(\left|\sum_{k\ne j}Y_k\right|<a\right).
\]

Now take independent fair signs \(\epsilon_j\) and use the single witness \(F=\operatorname{sgn}(\sum_j\epsilon_j|Y_j|)\). For each index with \(\rho_j>0\), use the test variable
\[
e_j=\epsilon_j\,1_{\{|Y_j|\ge a_j\}}/\sqrt{\rho_j}.
\]
These variables are orthonormal. Conditional on the magnitudes and other signs, \(\mathbb E_{\epsilon_j}[\epsilon_jF]=1_{\{-|Y_j|\le T<|Y_j|\}}\), where \(T=\sum_{k\ne j}\epsilon_k|Y_k|\). This handles ties and dominates \(1_{\{|T|<a_j\}}\) on the test event. By symmetry, \(T\) has the law of \(\sum_{k\ne j}Y_k\), independently of \(Y_j\). Hence \(\mathbb E[e_jF]\ge\sqrt{\rho_j}Q_j(a_j)/2\); Bessel proves (1).

**Symmetric scores.** In one block of size \(m\), write \(q(r)=P(2r-m)\) for the score at Hamming weight \(r\). Put \(w_r=2^{1-m}\binom{m-1}{r}\), \(M=\max_r w_r\), and let \(I_r=(\min(q(r),q(r+1)),\max(q(r),q(r+1))]\). The block influence is exactly
\[
m\sum_r w_r\,\Pr\!\left(\theta-\sum_{k\ne j}U_k\in I_r\right).
\]
Here \(M\le1/\sqrt m\): for both \(m=2h\) and \(m=2h+1\) the maximum is \(4^{-h}\binom{2h}{h}\), so the supplied `blockCentral_bounds` suffices.

Every superlevel set of \(w\) is consecutive. On it the edges split into at most \(d\) monotone runs, because the nonzero successive differences of \(q\) change sign at most \(d-1\) times. Within each run the half-open crossing intervals concatenate without overlap. Covering each concatenation of length \(L\) by at most \(1+L/a\) intervals of length \(a\), then integrating over superlevels, gives the proposed estimate
\[
I_j\le Q_j(a)\bigl(mdM+D/a\bigr),\qquad
D=m\sum_r w_r|q(r+1)-q(r)|.
\]
For \(v=\operatorname{Var}(U_j)\), the Walsh expansion gives \(\sum_i\mathbb E(U_j-U_j^{\oplus i})^2=4\sum_S |S|\widehat U_j(S)^2\le4dv\); hence \(D\le2\sqrt{mdv}\).

The requested separation holds at \(a=\sqrt v/4\) for \(v>0\). Indeed \(Z=U_j-U'_j\) has degree at most \(d\), \(\mathbb EZ^2=2v\), and \(\mathbb EZ^4\le9^d(\mathbb EZ^2)^2\). The last inequality follows by writing a cube polynomial as \(A+xB\): expansion and Cauchy–Schwarz give \(\|A+xB\|_4^2\le\|A\|_4^2+3\|B\|_4^2\), and induction uses \(\deg B\le d-1\). Splitting the second moment at \(a\) gives
\[
\rho_j\ge \frac{(1-a^2/(2v))^2}{2\cdot9^d}.
\tag{2}
\]
At the proposed scale this exceeds \(1/(4\cdot9^d)\). Thus (1) already gives \(4\cdot3^d(d+8\sqrt d)\sqrt n\).

The **polynomial dependence on \(d\)** comes from choosing the scale separately at each superlevel, still using the same \(F\). Fix \(0<t\le1\). Enlarge the active edge interval \(\{w_r\ge tM\}\) to \(J=\{w_r\ge tM/2\}\), and let \(L\) be its number of edges. Then \(LM\ge1/4\). In fact, if the half-maximum interval has \(L_0\) edges, moving \(L_0\) indices outward from a mode at least halves the mass. By log-concavity the same is true starting farther out. Summing length-\(L_0\) batches on both sides gives \(1\le 2L_0M\sum_{k\ge0}2^{-k}=4L_0M\). Every vertex incident to \(J\) has full-block mass at least \(tM/4\), since its mass is the average of its two adjacent deleted-bit masses, taking missing masses as zero.

Let \(R\) be the range of \(q\) on those integer vertices. If \(R=0\) there is no crossing to charge. Otherwise each of the bottom and top quarters of the score range contains at least \(L/(8d^2)\) vertices. For \(L<2d^2\) one extremizer suffices. For \(L\ge2d^2\), subtract the midpoint of the grid range and call the resulting polynomial \(g\). On the continuous vertex interval, Markov's polynomial inequality gives \(\|g'\|_\infty\le(2d^2/L)\|g\|_\infty\). Taking a nearest integer gives
\[
\|g\|_\infty\le R/2+(d^2/L)\|g\|_\infty\le R/2+\|g\|_\infty/2.
\]
Thus all vertices within grid distance \(L/(8d^2)\) of an extremizer differ from it in score by at most \(R/4\). At least one direction from the extremizer has that much room.

Each extreme quarter therefore has probability at least \(tML/(32d^2)\ge t/(128d^2)\). Given any copy score \(U'_j\), at least one entire quarter is at distance \(\ge R/4\) from it. After thinning, \(\rho_j\ge t/(256d^2)\) at scale \(a_j=R/4\). Meanwhile each of the at most \(d\) active concatenations fits in four intervals of length \(a_j\). By (1), at this \(t\), summing only over blocks with nonzero range,
\[
\sum_j m_jM_j\,4dQ_j(a_j)
\le 4d\sqrt n\left(\sum_jQ_j(a_j)^2\right)^{1/2}
\le 128d^2\sqrt{n/t}.
\]
Integrating from \(0\) to \(1\) counts each edge with its exact weight and yields \(256d^2\sqrt n\).

**Weighted squares.** Discard constant blocks. In a block with largest absolute loading \(M\), freeze that loading if \(|b|<M/2\); otherwise freeze nothing. Conditional on all frozen signs, write the score as \(U=\lambda(c+Z)^2\), where \(Z=\sum_i a_ix_i\), \(\sigma^2=\sum_i a_i^2\), and \(\max_i|a_i|\le2|c|\). Put \(s=|\lambda|\sigma(|c|+\sigma)\) and omit conditionally constant scores from the influence sum. Direct expansion gives
\[
v=\operatorname{Var}(U)=\lambda^2\!\left[4c^2\sigma^2+2\left(\sigma^4-\sum_i a_i^4\right)\right].
\]
For the unshifted case in the question, \(\max_i|a_i|\le|c|\); substituting \(\sum a_i^4\le c^2\sigma^2\) gives \(v-s^2\ge\lambda^2\sigma^2(|c|-\sigma)^2\ge0\). Even in the affine case, \(\sum a_i^4\le\min(\sigma^4,4c^2\sigma^2)\), so \(v\ge\lambda^2\max(\sigma^4,4c^2\sigma^2)\) and \(s\le3\sqrt v/2\). At \(a=s/2\), (2) with \(d=2\) gives \(\rho_j\ge(23/32)^2/(2\cdot81)>1/324\).

For a fixed residual threshold \(u\), put \(h=|u-\lambda c^2|\). Every real boundary root \(z\) satisfies \(h\le|\lambda||z|(2|c|+|z|)\). If \(H=h/s\ge1\), substituting \(|z|<\sigma\sqrt H/2\) makes the right side strictly less than \(sH\). Thus every root satisfies the proposed distance bound.

A halfspace cut at \(Z=z\), strict or weak, has influence at most \(2\sqrt m\,e^{-z^2/(4\sigma^2)}\). Indeed, orient the signs to make the halfspace monotone. For its sign \(G\), conditioning on each deleted bit gives \(I(G)=\mathbb E[G\sum_i x_i]\). Subtracting the constant sign on the side containing the origin and applying Cauchy–Schwarz bounds this by \(2\sqrt m\) times the square root of the outer-tail probability. That probability is at most \(e^{-z^2/(2\sigma^2)}\) by \(\prod_i\cosh(ra_i)\le e^{r^2\sigma^2/2}\) and exponential Markov; at \(z=0\) the trivial probability bound suffices.

A quadratic cut needs at most two such cuts, including a strict and a weak cut for an isolated equality. Its influence is therefore at most \(4\sqrt m\), improved to \(4\sqrt m\,e^{-h/(16s)}\) when \(h\ge s\). Each shell \(ka\le h<(k+1)a\) has outside probability at most \(2Q_j(a)\). Summing at \(a=s/2\) gives
\[
I_j\le 8\sqrt m\,Q_j(a)\left(2+\sum_{k\ge2}e^{-k/32}\right)
\le272\sqrt m\,Q_j(a).
\]
By (1), \(\sum_jQ_j(a_j)^2\le1296\), so unfrozen coordinates cost at most \(9792\sqrt n\), uniformly in the frozen assignment. Conversely, fixing all unfrozen coordinates leaves a single affine threshold in the frozen signs, since each block contributed at most one frozen sign. Its influence is at most the square root of their number by the same monotone identity and Cauchy–Schwarz. This proves the claimed \(9793\sqrt n\).

The witness line thus works for unequal blocks and unequal loadings. The unresolved step for `Problem.P` is structural: a general multilinear polynomial need not split into independent score blocks. Overlapping monomials invalidate the independent partition comparison in (1), and taking the entire cube as one block loses the univariate monotone-run estimate. Neither result decides the formal proposition.
