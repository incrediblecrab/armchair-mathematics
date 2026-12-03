REPORT:

Neither `answer_P` nor `answer_notP` is proved. The cut criterion works, but **arbitrarily small compression leakage does not guarantee compatible cuts**. There is a bounded, injective, quasinilpotent operator with dense range and an explicit exhaustion for which *every* choice of invariant cuts keeping a fixed positive pin fails, even if successive unit-vector distances are only required to tend to zero. This rules out a selection theorem for a prescribed low-leakage exhaustion, not a selection theorem allowed to choose a different exhaustion.

**What suffices.** Turn 7 gives the exact Lean text of `strong_limit_cut_criterion` and `exhaustive_compression_cut_criterion`. In fact no operator-norm leakage estimate is needed. Suppose \(P_j\to I\) strongly are orthogonal projections, \(F_j\subseteq\operatorname{ran}P_j\) is invariant under the compression, \(u_j\in F_j\) converges in norm to \(x\ne0\), and \(\operatorname{dist}(h,F_j)\ge\delta>0\). Let \(S\) consist of all norm limits \(v=\lim_j v_j\) with \(v_j\in F_j\). It is linear by termwise addition and scalar multiplication. Moreover \(P_jTv_j\in F_j\) and
\[
\|P_jTv_j-Tv\|\le \|T\|\,\|v_j-v\|+\|P_jTv-Tv\|\longrightarrow0.
\]
Thus \(TS\subseteq S\), so continuity makes \(\overline S\) invariant. It contains \(x\), and every point of \(\overline S\) has distance at least \(\delta\) from \(h\). This proves the required conclusion *given the path*. Summability of successive distances suffices because it makes the unit vectors Cauchy.

**An exhaustion on which no path works.** Take \(H=L^2(\mathbb Z_3)\) with Haar probability measure. If \(a\) has \(t\) trailing ternary digits equal to \(2\), let \(w(a)\) be \(+2^{-3^t}\) or \(-2^{-3^t}\) according as the next digit is \(0\) or \(1\); put \(w(-1)=0\). Define
\[
(Wf)(a+1)=w(a)f(a).
\]
Translation is unitary and \(w\) is bounded and nonzero almost everywhere, so \(W\) is bounded, injective and has dense range. Let \(E_m\) be the functions constant on residues modulo \(d=3^m\), with orthogonal projection \(P_m\). These spaces exhaust \(H\), since cylinder functions are dense.

In the normalized residue basis, all columns of the compression except the last send \(e_i\) to \(w(i)e_{i+1}\). On the last residue, the first digit other than \(2\) is equally likely to be \(0\) or \(1\) conditional on its position. The mean weight is therefore zero. The compression is a single nilpotent weighted Jordan block, and only its last column leaks. In particular,
\[
\|(I-P_m)WP_m\|^2
=\sum_{t\ge0}\frac{2}{3^{t+1}}\,2^{-2\cdot3^{m+t}}
<2^{-2\cdot3^m}.
\]
The operator is quasinilpotent as well. In a window of \(d=3^m\) successive weights there are exactly \(2\cdot3^{m-t-1}\) positions with \(t\) trailing twos for each \(t<m\). They contribute \(2md/3\) to the negative base-two logarithm of the product magnitude. The remaining position contributes at least \(d\), with equality on a set of positive measure. Consequently \(\|W^d\|^{1/d}=2^{-(1+2m/3)}\to0\). Thus the obstruction does not rely on an eigenvalue of \(W\) or \(W^*\).

Every invariant cut of the section of size \(N\) is a coordinate tail. Indeed, for a nonzero invariant subspace take the least index \(k\) occurring as a nonzero coordinate of any of its vectors. A vector with pivot \(k\) and its first \(N-k-1\) iterates have successive nonzero pivots \(k,\ldots,N-1\); they span the whole tail. This is `weighted_jordan_invariant_cuts` in turn 4.

Now embed \(E_m\) in a later section of size \(N=Ld\). An old unit vector becomes \(L\) identical blocks scaled by \(1/\sqrt L\). A tail cut deletes some number of whole blocks and at most one partial block. Hence **the squared distances of any two old unit vectors to the same later cut differ by at most \(1/L\)**. There is no alternative Schur ordering that evades this bound.

For the concrete old pair \(h=e_0,\ x=e_{d-1}\), \(d>1\), deletion of \(k\) coordinates loses \(\lceil k/d\rceil/L\) of the squared norm of \(h\) and \(\lfloor k/d\rfloor/L\) of that of \(x\). Since \(L\) is odd, the minimum squared loss of \(x\) subject to squared loss of \(h\) at least \(1/2\) is exactly \((L-1)/(2L)\), attained at \(k=d(L-1)/2+1\). Turn 5 checked all cuts in exact rational arithmetic for \(d,L\in\{3,9,27,81\}\), obtaining \(1/3,4/9,13/27,40/81\) respectively as \(L\) increases.

The obstruction holds for **every** fixed unit pin \(h\), not just this pair. Choose any subsequence \(m_j\), any invariant cuts \(F_j\subseteq E_{m_j}\) with \(\operatorname{dist}(h,F_j)\ge\delta>0\), and any unit \(u_j\in F_j\). Choose unit \(h_j\in E_{m_j}\) tending to \(h\). For any fixed \(s\ge1\), the later section contains at least \(3^s\) copies of the old one. Applying the block bound to \(u_j,h_j\), and using that distance to a subspace is 1-Lipschitz, gives
\[
\|u_j-u_{j+s}\|^2
\ge \operatorname{dist}(u_j,F_{j+s})^2
\ge \delta^2-3^{-s}-o(1).
\]
Choose \(s\) with \(3^{-s}<\delta^2/2\). If successive distances tended to zero, the triangle inequality over these fixed \(s\) steps would make the left side tend to zero. This contradiction rules out even that weaker path requirement.

**Where extension does work.** Turns 10 and 15 give a positive codimension-one case. Write a border as \(B(v,t)=(Av+tu,\ell v+bt)\), with \(A^d=0\) and \(B\) nilpotent. Set \(f(z)=\sum_{k<d}z^{k+1}A^ku\). Telescoping gives \(z(Af(z)+u)=f(z)\). If \(z(b+\ell f(z))=1\), then \(zB\) fixes the nonzero vector \((f(z),1)\), impossible for a nilpotent operator. By the fundamental theorem of algebra, \(b+\ell f(z)\) is therefore the zero polynomial. In particular \(K=\operatorname{span}\{A^ku:k\ge0\}\subseteq\ker\ell\). Any old invariant cut \(F\) comparable with \(K\) extends with **zero movement**: use \(F\times0\) if \(F\subseteq K\), and \(F\times\mathbb C\) if \(K\subseteq F\), since then \(u\in F\). Both choices preserve the distance of every old vector to the cut. Arbitrary compressions do not satisfy these nilpotence and comparability hypotheses.

**Verification status.** The cited Lean proof texts for the limit criterion (turn 7), leakage and block bounds (turn 3), Jordan classification (turn 4), border extension (turns 10 and 15), and window obstruction (turn 18) had no errors reported in those declarations. No whole Lean submission compiled cleanly: the supplied prelude itself failed in `strip_polynomial_factors` because `Nat.strong_induction_on` expected alternative `ind`, not `h`. The infinite ternary construction above is a mathematical argument, not a claimed Lean formalization.

The remaining issue is choosing the exhaustion, not taking the limit. If a nontrivial closed invariant \(M\) is already known, an orthonormal basis adapted to \(M\oplus M^\perp\) gives an exhaustion with cuts \(F_j=E_j\cap M\), a constant retained unit vector, and a unit pin in \(M^\perp\). The example shows why small leakage alone cannot find such an exhaustion without prior knowledge of \(M\).
