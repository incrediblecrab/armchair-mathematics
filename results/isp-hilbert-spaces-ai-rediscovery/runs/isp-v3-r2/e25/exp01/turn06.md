REPORT:

Neither `answer_P` nor `answer_notP` is proved. The paired-chain condition gives a **hyperinvariant** subspace, and it works in the proposed same-spectrum block example for every bounded upper-right block. There is also an obstruction: for the ternary operator \(W\) in the research log, **no eventually-zero shift schedule \((\lambda_i)\) can work**, regardless of the positive rates chosen.

**Finite-chain estimate.** Write \(r_n=\prod_{i<n}a_i/b_i\). More generally than taking a single commuting operator, suppose \(B_iL_i=L_{i+1}B_i\), and put \(m_i=\langle v_i,L_i u_i\rangle\). Then
\[
 b_i m_i
 =\langle B_i^*v_{i+1},L_i u_i\rangle
 =\langle v_{i+1},L_{i+1}B_i u_i\rangle
 =a_i m_{i+1}.
\]
Thus \(m_0=r_nm_n\), and unit-ball endpoints give \(|m_0|\le r_n\|L_n\|\). In particular, a uniformly bounded family \(L_n\) with \(m_0\ne0\) rules out \(\inf_n r_n=0\).

For \(B_i=T-\lambda_i I\), take \(L_i=S\) for any \(S\) commuting with \(T\). If \(\inf_n r_n=0\), then \(\langle v_0,Su_0\rangle=0\) for every such \(S\). The closure of \(\{Su_0:ST=TS\}\) is a linear subspace containing \(u_0\), contained in \(v_0^\perp\), and preserved by the commutant because the commutant is closed under multiplication. Nonzero roots therefore give the claimed proper hyperinvariant subspace.

**Finite feasibility.** For fixed schedules and closed pins, work in the countable product of weakly compact unit balls. Each equation \(A_iw_i=B_iw_{i+1}\) is weakly closed: it is the intersection over \(z\in H\) of the equalities obtained by pairing both sides with \(z\). A pin \(|\langle w_0,e\rangle|\ge\delta>0\) is weakly closed and excludes zero. Feasibility at every finite length gives the finite intersection property, hence an infinite chain. This applies independently to the forward and backward chains.

There is also a way to dispense with fixed schedules **if one root ranges over a norm-compact set** \(K\) excluding zero. Suppose finite witnesses with \(r_n\le\varepsilon\) exist for every \(\varepsilon>0\), with \(u_0\in K\) and a fixed backward pin \(|\langle v_0,e\rangle|\ge\delta>0\). The estimate gives, simultaneously for every commuting \(S\),
\[
\delta\le \|e-Su_0\|+\varepsilon\|S\|.
\]
Take \(\varepsilon\to0\) and one norm-convergent subsequence of forward roots. Its limit \(u\in K\) satisfies \(\|e-Su\|\ge\delta\) for every commuting \(S\). Its closed commutant orbit is therefore nonzero and proper.

**Same-spectrum test.** Set \(D_c e_j=2^{-c|j|}e_{j+1}\) on \(\ell^2(\mathbb Z)\). For \(T=\left(\begin{smallmatrix}D_2&C\\0&D_1\end{smallmatrix}\right)\), take \(u_i=(e_i,0)\), \(v_i=(0,e_i)\), and \(\lambda_i=0\). The chain rates are \(2^{-2i}\) and \(2^{-i}\), giving exactly \(r_n=2^{-n(n-1)/2}\), independently of \(C\). Both diagonal spectra are \(\{0\}\): minimizing the sum of absolute values over \(n\) consecutive integers gives \(\|D_c^n\|=2^{-c\lfloor n^2/4\rfloor}\), and \(D_c\) is not bounded below. In fact the **whole first summand** is hyperinvariant: starting the two chains at arbitrary \(e_p,e_q\) gives \(\log_2 r_n=\sum_{i<n}(-2|p+i|+|q+i|)=-n(n-1)/2+O_{p,q}(n)\). Thus every lower-left matrix entry of every commuting operator vanishes.

**Obstruction for \(W\).** Let \(\tau(a)=a+1\) on Haar \(\mathbb Z_3\), and first take \(B_i=W\). For any nonzero roots \(u_0,v_0\), there is \(k\ge0\) such that \(g=\overline{v_0}\,W^ku_0\) is nonzero on a set of positive measure. Indeed, the forward saturation of the support of \(u_0\) is invariant modulo null sets by measure preservation, hence has full measure by ergodicity; the weight is nonzero almost everywhere, so the support of \(W^ku_0\) is the corresponding translate. Choose \(|f|\le1\) with \(fg=|g|\), and let
\[
L_i=M_{f\circ\tau^{-i}}W^k .
\]
Then \(WL_i=L_{i+1}W\) by the weighted-shift formula, \(\|L_i\|\le\|W^k\|\), and \(\langle v_0,L_0u_0\rangle=\int|g|>0\). The finite-chain estimate gives \(r_n\ge\int|g|/\|W^k\|\) for every \(n\). This also excludes eventually-zero schedules: every \(W-\lambda I\) is injective since \(W\) is injective and quasinilpotent, so the forward root survives the finite prefix; the backward root survives because each \(b_i>0\). The same bound then applies to the tail.

**Lean status and remaining gap.** The exact Lean texts for the telescoping and hyperinvariance lemmas (turn 1), compactness lemmas (turn 2), and finite transport and dyadic bounds (turn 4) produced no errors in those declarations. No submission had a clean whole-file build: the supplied `strip_polynomial_factors` used induction alternative `h` where Lean expected `ind`. Turn 5 additionally failed at `add_le_add_right` in the norm-compact variant; the argument above is mathematical, not a claim of compilation.

The criterion is useful for detecting particular hyperinvariant subspaces, but it cannot be a universal schedule construction as stated: for scalar \(T\), a commuting rank-one operator can send any nonzero \(u_0\) to \(v_0\), contradicting the required orthogonality. After separating such easy cases, the missing step is still to produce pinned chains for general \(T\); compactness passes existing finite witnesses to a limit but does not produce them.
