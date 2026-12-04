REPORT:

Neither `answer_P` nor `answer_notP` is proved. The flag construction does meet the proposed progress signal for a class of nonnormal operators: for every diagonal distortion \(T=DAD^{-1}\) of the half-line path adjacency \(A\), with \(1\le D_{jj}\le2\), **one explicit coordinate-tail schedule and the same two unit probes work at every compression size \(n\ge32\)**. The quadratic-form difference is at least \(1/2\). The flags are ordered by increasing eigenvalue, without shuffling. What remains missing is a feasibility argument for arbitrary \(T\).

**Why the flag criterion suffices.** Let \(C_n\) be a coordinate compression of \(T\), let \(P_k\) be the orthogonal projections onto a nested \(C_n\)-invariant flag, and put \(Q_k=I-P_k\) on the compression space. Invariance gives \(Q_kC_n=Q_kC_nQ_k\), so
\[
\|Q_kC_nx\|^2\le\|T\|^2\|Q_kx\|^2.
\]
Also \(Q_iQ_j=Q_{\max(i,j)}\). Thus if \(G_n=\sum_k\alpha_kQ_k\), with nonnegative weights summing to one, expanding \(G_n^r\) gives another convex combination of the same \(Q_k\), for every integer \(r\ge1\). Summing the preceding inequalities proves
\[
C_n^*G_n^rC_n\le \|T\|^2G_n^r.
\]

Extend the compressions and \(G_n\) by zero. Uniformly vanishing coordinate tails of \(G_ne_j\) make each such column sequence precompact: its head is bounded in finite dimension and its tail is uniformly small. Diagonal extraction gives convergence on every basis vector, and \(\|G_n\|\le1\) extends this to strong convergence on the whole space along one subsequence. The limit \(G\) is a positive contraction. Since \(C_n\to T\) strongly and all operators involved are uniformly bounded, fixed powers and products converge strongly; passing to quadratic forms gives \(T^*G^rT\le\|T\|^2G^r\).

A fixed positive difference between quadratic forms on two unit probes makes \(G\) nonscalar. Choose \(a\) strictly between two points of its spectrum. For \(x\in M=\mathbf1_{[0,a]}(G)H\) and \(a<b\le1\),
\[
b^r\|\mathbf1_{[b,1]}(G)Tx\|^2
\le \langle Tx,G^rTx\rangle
\le \|T\|^2a^r\|x\|^2.
\]
Taking \(r\to\infty\), then \(b\downarrow a\), gives \(Tx\in M\). Both \(M\) and \(M^\perp\) are nonzero by the choice of \(a\). This implication needs no endpoint eigenvectors.

**The benchmark and the distorted flags.** Number the sites from \(1\). Write \(A_n\) for the \(n\)-site path adjacency, \(B_n=(2I+A_n)/4\), and \(E_t=\mathbf1_{[0,t]}(B_n)\). For the undistorted path,
\[
G_n=\int_0^1(I-E_t)\,dt=B_n.
\]
Every column has bandwidth one, and the quadratic forms on \((e_1+e_2)/\sqrt2\) and \((e_1-e_2)/\sqrt2\) differ by \(1/2\) for all \(n\ge2\).

Now let \(D\) denote the diagonal distortion restricted to the compression, \(C_n=DA_nD^{-1}\), and \(P_t\) the **orthogonal** projection onto \(D\operatorname{ran}E_t\), not the generally nonorthogonal projection \(DE_tD^{-1}\). These ranges form an invariant flag. Set \(G_n=\int_0^1(I-P_t)\,dt\); this is a finite flag mixture whose weights are the lengths of the intervals between successive spectral levels. In the exact five-site calculation with \(D=\operatorname{diag}(1,2,3/2,1,7/4)\), \(G_nC_n\ne C_nG_n\), so the flag inequality here is not just commutation.

**Uniform pin.** Let \(u_+\) be flat and \(u_-\) alternating on the first \(32\) sites, zero elsewhere, both normalized. Counting the \(31\) internal edges gives, for every \(n\ge32\),
\[
\langle u_-,B_nu_-\rangle
=\langle u_+,(I-B_n)u_+\rangle=1/64.
\]
Approximate \(u_-\) in \(D\operatorname{ran}E_t\) by \((2/3)DE_tu_-\). Since \(\|I-(2/3)D\|\le1/3\) and \(\|(2/3)D\|\le4/3\),
\[
\|(I-P_t)u_-\|\le 1/3+(4/3)\|(I-E_t)u_-\|.
\]
Taking the \(L^2(dt)\) norm bounds \(\langle u_-,G_nu_-\rangle^{1/2}\) by \(1/3+(4/3)/8=1/2\). On the other side, \((D\operatorname{ran}E_t)^\perp=D^{-1}\operatorname{ran}(I-E_t)\). Approximate \(u_+\) there by \((4/3)D^{-1}(I-E_t)u_+\); the same bounds apply because \(1/2\le D^{-1}\le1\). Thus \(\langle u_+,(I-G_n)u_+\rangle^{1/2}\le1/2\). The two \(G_n\) quadratic forms are therefore at least \(3/4\) and at most \(1/4\), respectively. In the strong limit, \(a=1/2\) works in the spectral-subspace argument.

**Uniform coordinate tails.** Put \(h(j)=\lfloor\log_4 j\rfloor\) and \(\rho=129/128\). The explicit estimate is
\[
\left\|\mathbf1_{\{i\ge 4^{\,h(j)+128(m+3)}\}}G_ne_j\right\|\le2^{-m}
\qquad(m\ge0).
\]
Here is the bound independently of finite-size testing. The sine eigenvectors give \(E_t(i,j)\) as \(1/(n+1)\) times the difference of two cosine sums, at frequencies \(i-j\) and \(i+j\), over a consecutive interval of eigenvalue indices. The geometric-sum bound at frequency \(q\) is \(1/|\sin(\pi q/(2(n+1)))|\). For \(i\ne j\), both frequencies have distance at least \(|i-j|\) from \(2(n+1)\mathbb Z\). The sine chord bound therefore gives \(|E_t(i,j)|\le2/|i-j|\).

Partition sites into shells \(4^h\le j<4^{h+1}\). For \(\ell\ge h+2\), the shells are separated by at least \(3\cdot4^\ell/4\) and have sizes at most \(3\cdot4^h,3\cdot4^\ell\). Hence their block of \(E_t\) has Hilbert–Schmidt norm at most \(8\,2^{-(\ell-h)}\). For adjacent shells the operator norm is at most one. Set \(W_{jj}=\rho^{h(j)}\). Summing the norms of the block diagonals of \(WE_tW^{-1}-E_t\) gives
\[
\|WE_tW^{-1}\|\le M
:=1+8\sum_{d\ge1}2^{-d}(\rho^d-\rho^{-d})
=1+8\left(\frac{\rho}{2-\rho}-\frac1{2\rho-1}\right)<5/4.
\]

With \(R=I-(2/5)D^2\), one has \(\|R\|\le3/5\) and
\[
P_t=(2/5)DE_t(I-RE_t)^{-1}D.
\]
Indeed, this is the range-projection formula for \(D|_{\operatorname{ran}E_t}\): on \(\operatorname{ran}E_t\), \(I-E_tRE_t=(2/5)E_tD^2E_t\). Since \(W\) commutes with \(D,R\), the Neumann series gives
\[
\|WP_tW^{-1}\|\le \frac{(8/5)M}{1-(3/5)M}<8.
\]
Consequently the part of \(P_te_j\) on shells \(h\ge s>h(j)\) has norm at most \(8\rho^{h(j)-s}\). The identity contributes nothing on those shells, so integration gives the same bound for \(G_ne_j\). Taking \(s=h(j)+128(m+3)\) proves the schedule because \(\rho^{128}\ge2\).

**Additional exact checks.** For alternating diagonal values \(a,b>0\), splitting the path by parity gives singular pairs on which \(A_n=\left(\begin{smallmatrix}0&t\\t&0\end{smallmatrix}\right)\). The ordered orthonormal flag basis on such a pair is proportional to \((a,-b),(b,a)\); its \(G_n\) levels are \((2-t)/4,(2+t)/4\). Multiplying out gives
\[
4G_n-2I=\frac{b^2-a^2}{a^2+b^2}J|A_n|+\frac{2ab}{a^2+b^2}A_n,
\]
where \(J\) is \(+1\) on the \(a\)-sites and \(-1\) on the \(b\)-sites. At \(a=1,b=2\) the two-site pin is exactly \(2/5\), since \(|A_n|\) preserves parity. Truncating the binomial series for \(2\sqrt{I-(I-A_n^2/4)}\) after degree \(m\) approximates \(|A_n|\) by a bandwidth-\(2m\) matrix with error at most \(2\binom{2m}{m}/4^m\): the omitted absolute coefficients telescope to this bound.

A smaller, distortion-dependent pair of probes comes from \(x_\pm=(2I\pm A_n)^m e_1\). For \(n\ge m+1\), the low energy of normalized \(x_-\) and the complementary high energy of normalized \(x_+\) are both \(3/(4m+6)\). Indeed, the moments of \(2I+A_n\) at \(e_1\) through degree \(2m+1\) are \(\mathrm{Cat}_{k+1}\) at degree \(k\): the walks are nonnegative Motzkin excursions with two horizontal colors, obtained by removing the outer steps of a Dyck excursion of length \(2k+2\) and pairing the remaining steps. The far boundary cannot be reached and crossed on a returning walk of this length. The ratio of consecutive Catalan moments gives the stated energy, and parity gives the other sign. Using normalized \(Dx_-\) and \(D^{-1}x_+\) increases either error energy by at most \(\|D\|^2\|D^{-1}\|^2\le4\), by approximation in the two distorted ranges. Thus \(m=11\) gives a pin of at least \(13/25\) on twelve sites. A separate cutoff check gave \(\int_0^1|F_t(s)-\mathbf1_{s\le t}|^2dt\le1/(2\sqrt d)\) for \(F_t(s)=\Pr[X\le t]\), \(dX\sim\mathrm{Bin}(d,s)\): the squared error is bounded by the absolute error, whose integral is \(\mathbb E|X-s|\le\sqrt{s(1-s)/d}\).

**Lean status and obstruction.** The exact Lean texts for `flag_complement_estimate`, `flag_power_weighted_tail_estimate`, `flag_mixture_power_positive`, and `flag_separated_strong_limits_give_invariant` are in turns 1, 2, and 4. Those declarations had no local errors; turn 4 corrected turn 3’s failed `Tendsto` step. No submitted Lean file compiled cleanly: each run hit the supplied library’s `strip_polynomial_factors` induction alternative (`h`, expected `ind`). The exact Python checks exited successfully. The general obstacle is mathematical, not that compiler error: the tail proof uses localization of ordered path spectral projections, and the pin proof uses low- and high-energy probes surviving a bounded diagonal similarity. Neither estimate has been established for the invariant flags of arbitrary compressions.
