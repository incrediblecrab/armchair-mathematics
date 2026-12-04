REPORT:

Neither `answer_P` nor `answer_notP` is proved. The commutator certificate gives a **hyperinvariant** subspace, without needing a weak cluster point. The nonnormal finite-section test also gives a sharp obstruction: compression can show pin \(1\) and zero leakage for every section even though, for the full operator and the same vectors, leakage is always at least the pin.

**Certificate.** Write \(C_n=[T,B_n]=u\otimes f_n+E_n\), where \(\|f_n\|\le1\), \(|f_n(v)|\ge\delta>0\), \(u\ne0\), and \(\|E_n\|_1\to0\). For every \(A\) commuting with \(T\), finite-rank trace cyclicity gives
\[
0=\operatorname{tr}(AC_n)=f_n(Au)+\operatorname{tr}(AE_n).
\]
Thus \(|f_n(Au)|\le\|A\|\|E_n\|_1\to0\). Since \(\delta\le\|v-Au\|+|f_n(Au)|\), every \(Au\) stays at distance at least \(\delta\) from \(v\). The commutant is a unital algebra, so \(M=\overline{\{Au:AT=TA\}}\) is a closed linear subspace containing \(u\), missing \(v\), and preserved by the entire commutant. For the proposed certificate take \(f_n(x)=\langle u,C_nx\rangle\) and \(E_n=(I-P_u)C_n\), with \(u\) unit.

The exact Lean text for `finite_rank_leakage_certificate` and its helper lemmas is in Turn 5; `rank_one_slice_telescope` is in Turn 4. The Lean certificate measures leakage by \(\sum_j\|g_j\|\|w_j\|\) for an explicit finite decomposition of \(E_n\); a finite singular-value decomposition attains \(\|E_n\|_1\). Neither run reported an error in those submitted declarations. **Neither whole file compiled cleanly:** the supplied `strip_polynomial_factors` used induction alternative `h` where the compiler expected `ind`.

**Multiplication calibration.** For \(T=M_t\) and the two stated support intervals, telescoping gives
\[
[T,B_N]=u\otimes v^*-T^{-N}u\otimes((T^*)^Nv)^*.
\]
The two factors of the error have norms at most \((4/7)^N\) and \((5/4)^N\), so its trace norm is at most \(r^N\), \(r=5/7\). Dividing \(B_N\) by \(1+r^N\) gives commutators of trace norm at most one, leakage at most \(r^N/(1+r^N)\), and real pin at least \((1-r^N)/(1+r^N)\ge1/6\) for every \(N\ge1\).

**Sharp nonnormal test.** On \(\ell^2(\mathbb Z)\), take \(Te_j=w_je_{j+1}\), with \(w_1=2\) and all other weights one. Fix \(u=e_1,\ v=e_0\). For the diagonal projection \(D_N\) onto indices \([-N,0]\), the full commutator is
\[
[T,D_N]=e_1\otimes e_0^*-e_{-N}\otimes e_{-N-1}^*.
\]
Indeed its coefficient at input \(j\) is \(w_j(1_{[-N,0]}(j)-1_{[-N,0]}(j+1))\). Compression to \([-N,N+1]\) deletes the second term. In the full space the two terms have orthogonal inputs and orthogonal outputs, so the trace norm is two and the leakage is one for every \(N\).

In fact, for **any** finite-rank \(B\), under \(\|C\|_1\le1\) and \(\|(I-P_u)C\|_1\le\varepsilon\), \(C=[T,B]\), the largest achievable real pin is exactly \(\min(\varepsilon,1/2)\). To see the upper bounds, put \(A=T^{-1}\). Then \(Au=v\), \(\|A\|=1\), and \(\operatorname{tr}(AC)=0\), so
\[
\langle u,Cv\rangle
=\operatorname{tr}(AP_uC)
=-\operatorname{tr}(A(I-P_u)C)
=\operatorname{tr}\bigl(A(P_u-I/2)C\bigr).
\]
The last two expressions bound the modulus by \(\varepsilon\) and \(1/2\), respectively. Taking \(B=\min(\varepsilon,1/2)D_N\) attains both constraints and the claimed pin. Thus changing the finite-rank search space cannot rescue this fixed pair.

The missing step is existence of a suitable pair for an arbitrary nonscalar \(T\). Indeed, conversely, if a proper nonzero hyperinvariant \(M\) is already known, unit \(u\in M\) and \(v\in M^\perp\) give \(\operatorname{tr}(A(u\otimes v^*))=0\) for every \(A\) commuting with \(T\). By trace duality and Hahn–Banach, \(u\otimes v^*\) is then in the trace-norm closure of the finite-rank commutators: their annihilator consists exactly of those \(A\) with \(AT=TA\), since rank-one \(B\) detect \(AT-TA\) in \(\operatorname{tr}((AT-TA)B)\). The certificate therefore characterizes hyperinvariance; finite-section feasibility without full boundary control does not establish it.
