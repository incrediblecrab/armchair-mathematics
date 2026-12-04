REPORT:

For disjoint blocks \(B_j\) of arbitrary sizes \(m_j\) and arbitrary real weights \(\lambda_j\), I obtain the paper bound
\[
I\!\left(\operatorname{sgn}\!\left(\sum_j\lambda_j
       \Bigl(\sum_{i\in B_j}x_i\Bigr)^2-t\right)\right)
\le 4{,}896{,}000\sqrt{\sum_j m_j}.
\]
The constant is independent of the number of blocks and the ratios of their weights. This establishes the proposed block estimate, not either Lean target.

**Block flux.** Absorb constant blocks into \(t\), so \(m_j\ge2\) and \(\lambda_j\ne0\). Write \(V_j=\lambda_j S_j^2\), \(T_j=\sum_{k\ne j}V_k\), \(s_j=|\lambda_j|m_j\), and
\[
Q_j=\sup_u\Pr(|T_j-u|\le s_j/16).
\]
I claim that the influence contributed by block \(j\) satisfies \(I_j\le34\sqrt{m_j}\,Q_j\).

Fix \(j\), abbreviate \(m=m_j\), and set \(A=(t-T_j)/\lambda_j\). Upon deleting the tested coordinate from the block, let \(R\) be the sum of its remaining \(m-1\) signs. For \(r=|R|>0\), the two endpoint squares are \((r-1)^2\) and \((r+1)^2\). Crossing occurs precisely when \(A\in J_r\), where
\[
J_r=
\begin{cases}
((r-1)^2,(r+1)^2],&\lambda_j>0,\\
[(r-1)^2,(r+1)^2),&\lambda_j<0.
\end{cases}
\]
For \(r=0\) there is no crossing. Thus ties are accounted for, and the intervals for successive admissible positive \(r\), spaced by two, are disjoint and adjacent.

Put \(w_r=\Pr(|R|=r)\) and \(q_r=\Pr(A\in J_r)\) for these positive \(r\). Independence gives \(I_j/m=\sum_r w_rq_r\). The \(w_r\) are nonincreasing, and their maximum is at most \(2/\sqrt m\): writing \(b=\lfloor m/2\rfloor\), the largest *unfolded* point mass is \(\binom{2b}{b}/4^b\) for either parity of \(m\). By `blockCentral_bounds` it is at most \(1/\sqrt{2b+1}\le1/\sqrt m\).

The union of the shells through \(r\) has length \(L_r=\sum_{v\le r}4v\), with \(v\) ranging over admissible positive values. It can be covered by at most \(1+8L_r/m\) intervals of length \(m/8\). Each has \(A\)-mass at most \(Q_j\), since its image under \(a\mapsto t-\lambda_j a\) has length \(s_j/8\). Set \(w_{r+2}=0\) beyond the last shell. Summation by parts now gives
\[
\begin{aligned}
I_j/m
&=\sum_r(w_r-w_{r+2})\sum_{v\le r}q_v\\
&\le Q_j\left(\max_r w_r+\frac{32}{m}\sum_r r w_r\right).
\end{aligned}
\]
The last sum is \(\mathbb E|R|\le\sqrt{\mathbb ER^2}=\sqrt{m-1}\), proving the claim, including \(m=2\).

The proposed exponential bin estimate also holds. For \(p_r=\Pr(R=r)\) and \(\delta=(m-1)\bmod 2\),
\[
\frac{p_{r+2}}{p_r}=\frac{m-1-r}{m+1+r}\le e^{-(r+1)/m},
\qquad
p_r\le m^{-1/2}e^{-(r^2-\delta^2)/(4m)}
\]
by multiplying from \(\delta\) to \(r\). If \(A\in[hm/8,(h+1)m/8)\) is in an active shell, then \(hm/8\le(r+1)^2\le2r^2+2\). There is at most one such \(r\), so the conditional block flux is at most \(2mp_r\le2e^{1/4}\sqrt m\,e^{-h/64}\). The prefix calculation above avoids the loss from summing this exponential envelope.

**Reusable triangular-kernel comparison.** Let \(U_k\) be independent real scores, \(U'_k\) independent copies, and \(D_k\) independent fair \(0,1\) bits independent of the scores. Set \(Y_k=D_k(U_k-U'_k)\). For every \(a>0\),
\[
\sup_u\Pr\!\left(\left|\sum_k U_k-u\right|\le a/2\right)
\le 2\Pr\!\left(\left|\sum_kY_k\right|<a\right).
\]
Here is a proof without Fourier inversion. Put \(K(z)=(1-|z|/a)_+\) and \(g_X(v)=\Pr(v\in[X,X+a])\). For independent \(X,Z\), interval overlap gives \(\mathbb EK(X-Z)=a^{-1}\int g_Xg_Z\). Consequently \(2g_Xg_Z\le g_X^2+g_Z^2\) yields
\[
2\mathbb EK(X-Z)\le\mathbb EK(X-X')+\mathbb EK(Z-Z')
\]
with independent copies. For a fixed subset \(H\), apply this to \(X=\sum_{k\in H}U_k\) and \(Z=u-\sum_{k\notin H}U_k\). Average over a uniform random subset \(H\). The left argument is always \(\sum_kU_k-u\); each right-hand expectation becomes \(\mathbb EK(\sum_kY_k)\), since the complement is also uniform and \(K\) is even. The comparison follows from \(\tfrac12\mathbf1_{\{|z|\le a/2\}}\le K(z)\le\mathbf1_{\{|z|<a\}}\).

**Simultaneous concentration bound.** Take \(U_j=V_j\). For \(Z=S_j^2/m_j\), the verified even moments give
\[
\mathbb EZ=1,\quad \mathbb EZ^2=3-2/m_j\ge2,\quad
\mathbb EZ^3=15-30/m_j+16/m_j^2\le15.
\]
Hence `block_energy_clusters` gives \(\Pr(Z\le5/4)\ge1/5\) and \(\Pr(Z\ge3/2)\ge1/14400\). Two independent copies landing in opposite clusters, in either order, differ by at least \(1/4\). Including the fair bit \(D_j\), this gives \(\Pr(|Y_j|\ge s_j/4)\ge1/72000\).

Take independent fair signs \(\varepsilon_k\), independent of the magnitudes, and a **single** function \(F=\operatorname{sgn}(\sum_k\varepsilon_k|Y_k|)\). Write \(H_j=\sum_{k\ne j}\varepsilon_k|Y_k|\). Conditional on the magnitudes and all other signs, the mean of \(\varepsilon_jF\) is
\[
\frac{\operatorname{sgn}(H_j+|Y_j|)-\operatorname{sgn}(H_j-|Y_j|)}2.
\]
It is nonnegative, and equals one if \(|H_j|<s_j/8\) and \(|Y_j|\ge s_j/4\). These events are independent. By symmetry and independence of the \(Y_k\), \(H_j\) has the law of \(\sum_{k\ne j}Y_k\). The triangular comparison on the other blocks with \(a=s_j/8\) therefore gives
\[
\mathbb E[\varepsilon_jF]\ge Q_j/144000.
\]
The signs are orthonormal on the joint probability space. Bessel’s inequality gives \(\sum_j(\mathbb E[\varepsilon_jF])^2\le\mathbb EF^2=1\), hence \(\sum_jQ_j^2\le144000^2\). Cauchy–Schwarz applied to \(34\sum_j\sqrt{m_j}Q_j\) proves the stated result.

The limitation is disjointness: it makes the deleted-block threshold independent of the tested block and makes the triangular comparison applicable to the other scores. An arbitrary multilinear quadratic can have overlapping interactions with neither property. Thus this closes the weighted disjoint-square line, but supplies no proof of `answer_P` or `answer_notP`.
