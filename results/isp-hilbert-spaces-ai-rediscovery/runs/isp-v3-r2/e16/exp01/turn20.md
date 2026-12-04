REPORT:

Neither `answer_P` nor `answer_notP` is proved. For the ternary operator \(W\), **every nonzero vector of Schmidt rank one across unboundedly many digit cuts is cyclic**. I also obtained a family of sums that have rank at least two at every sufficiently late cut and are nevertheless cyclic. In one such example, isolating either summand requires polynomial operators of unbounded norm, even for weak recovery.

**Rank-one cuts.** Fix \(d=3^m\), let \(E_jv\) put the tail vector \(v\) in head coordinate \(j\), and write \(b_j=\prod_{i<j}w(i)\), \(\beta_m=b_{d-1}\). Advancing \(d\) times traverses every internal head edge once and the wrap edge once. Hence \(W^d=\beta_m I_d\otimes W_m\), and
\[
W^{dk+j}E_0v=\beta_m^k b_j E_jW_m^kv\qquad(0\le j<d).
\]
All these scalar factors are nonzero. Taking closed linear spans gives \(K_W(E_0v)=\mathbb C^d\otimes K_{W_m}(v)\).

For a nonzero head \(h\), set \(p(z)=\sum_{j<d}(h_j/b_j)z^j\). Then \(h\otimes v=p(W)E_0v\). To see why this does not shrink the cyclic space, let \(M\) be any closed \(W\)-invariant subspace. If \((W-\lambda I)y\in M\) with \(\lambda\ne0\), then \(y\equiv\lambda^{-n}W^ny\bmod M\), and the right side tends to zero by quasinilpotence. If \(Wy\in M\), use instead
\[
D_m=-3(\beta_m a_m)^{-2}W^{2d}\ \longrightarrow\ I
\quad\text{weakly}.
\]
Indeed, \(\|D_m\|\le3\), and on the tail the mean two-step weight is exactly \(-a_m^2/3\): starting at digit zero gives \(-a_m^2\), while starting at digits one and two gives opposite wrap terms. Thus the matrix coefficients agree with those of \(I\) on any fixed pair of cylinders once the cut contains both. Cylinder density gives the weak limit. Since \(D_my\in M\) and \(M\) is weakly closed, \(y\in M\). Stripping the linear factors of \(p\) now proves
\[
K_W(h\otimes v)=\mathbb C^d\otimes K_{W_m}(v).
\]

Suppose \(x\ne0\) has such factorizations at unbounded cuts. At each cut, the orthogonal projection \(\Pi\) onto the **same** space \(K_W(x)\) commutes with every head matrix. In particular it commutes with head averaging. These averages are contractions and send each fixed cylinder function to its global mean at every sufficiently large cut. They therefore converge strongly to the projection onto constants. Consequently \(\Pi1=c1\). Multiplication by any cylinder function \(f\) is also a head matrix at a sufficiently large cut, so \(\Pi f=f\Pi1=cf\). Density gives \(\Pi=cI\); since \(\Pi\) is a nonzero projection, \(\Pi=I\).

**A genuine two-product test.** Take consecutive blocks of \(j+1\) ternary digits, indexed by \(j\ge0\). Write \(m_j=j(j+1)/2\), \(d_j=3^{m_j}\), and \(r_j=3^{j+1}\). Let \(g_j\) equal one at every block entry except the last, where it is zero. Define
\[
u=\prod_{j\ge0}g_j,\qquad
F(z)=\prod_{j\ge0}(1+z^{d_j}),\qquad v=F(W)u .
\]
Here \(\|u\|_2^2=\prod_j(1-1/r_j)\ge1-\sum_j1/r_j=1/2\). The scalar product defining \(F\) converges locally uniformly on the open unit disk, and the operator product converges in norm since \(\|W\|=1/2\).

Crucially, \(v\) is itself a block product. Apply the factors in increasing order. At step \(j\), \(W^{d_j}\) acts as \(\beta_{m_j}W_{m_j}\) on the tail without changing the preceding blocks. The last entry of the still-unmodified \(g_j\) is zero, so the wrap contributes nothing. This replaces just \(g_j\) by \(g'_j=g_j+\beta_{m_j}J_jg_j\), where \(J_j\) is the internal weighted advance with zero wrap. The finite replacements converge in \(L^2\) by the operator-product convergence. Each \(g'_j\) equals one at entry zero and is nonzero at the last entry, so it is not proportional to \(g_j\). The limiting product is nonzero because \(F(W)\) is invertible, as shown below.

At every boundary after the first block, both the two head factors and the two tail factors are linearly independent: on either side one can restrict a block to its last entry, killing the original product but not the modified one. Thus \(\alpha u+\beta v\) has Schmidt rank two there whenever \(\alpha\beta\ne0\). An internal cut cannot restore rank one at late positions: restricting both parts of the split block to entry zero leaves the independent products on the preceding and following blocks.

Nevertheless, **every nonzero linear combination is cyclic**. Write
\[
\alpha+\beta F(z)=z^kG(z),\qquad G(0)\ne0.
\]
Here \(k=0\) unless \(\alpha+\beta=0\), in which case \(k=1\) because \(F'(0)=1\). The operator \(G(W)=G(0)(I+WC)\), with \(C\) an analytic function of \(W\), has inverse in the norm-closed polynomial algebra: \(\|(WC)^n\|\le\|W^n\|\|C\|^n\), so the inverse geometric series converges. This also proves the claimed invertibility of \(F(W)\). For \(x=\alpha u+\beta v\), applying \(G(W)^{-1}\) inside \(K_W(x)\) gives \(W^ku\). Stripping \(W\) if necessary gives \(u\in K_W(x)\). The rank-one result makes \(u\) cyclic.

**Why bounded isolation fails.** Take the exact cancellation \(x=v-u\). Then \(x\in\operatorname{ran}W\), but neither summand is in that range. Indeed, on the cylinder \(A_j\) where the first \(m_j\) digits vanish,
\[
\|1_{A_j}u\|_2^2=d_j^{-1}\prod_{\ell\ge j}(1-1/r_\ell)\ge(2d_j)^{-1}.
\]
Every edge entering \(A_j\) has weight of magnitude at most \(a_{m_j}=2^{-d_j}\). Thus \(u=Wy\) would force \(\|y\|\ge 2^{d_j}/\sqrt{2d_j}\) for every \(j\), which is impossible. Since \(v-u\in\operatorname{ran}W\), also \(v\notin\operatorname{ran}W\). Now write \(x=Wz\). If uniformly bounded operators \(B_n\) commuting with \(W\) recovered either summand weakly from \(x\), then \(B_nx=W B_nz\) would have its weak limit in the image under \(W\) of a weakly compact ball. That image lies in \(\operatorname{ran}W\), a contradiction. This rules out bounded decoders, **not** polynomial orbit closure.

**Lean status and remaining gap.** The exact Lean texts for the Walsh commutant are in turn 2 (`walsh_row_strong_limit`, `walsh_unbounded_cut_commutant`, `walsh_scalar_projection_identity`); the finite-cut orbit and interpolation proofs are in turns 3 and 5. The local no-wrap calculation and rank-two minor are in turn 10, and the weak bounded-decoder range obstruction is in turn 17. Those appended declarations had no reported errors. No enclosing run compiled cleanly: the supplied `strip_polynomial_factors` fails at `| h d ih =>`, where this Lean version expects `| ind d ih =>`. The concrete infinite-product example above is an analytic argument, not an end-to-end Lean declaration.

The rank-one line succeeds, and the transfer calculation isolates summands for a genuine rank-two family. For arbitrary pairs of block products there is no established relation \(v=F(W)u\), nor another construction isolating a summand. Even proving cyclicity for all such pairs would still leave general vectors untreated.
