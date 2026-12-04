REPORT:
Neither `answer_P` nor `answer_notP` is proved. I obtained the finite-dimensional trace duality, an explicit positive primal certificate proving convergence to the squared orbit distance, and the bilateral-shift optimum of one. The missing step is a positive lower bound at unbounded horizons with witnesses in one fixed norm-compact set. Without that compactness requirement, **every** contraction attains the largest possible value at every finite horizon.

**Finite duality.** Let \(\|T\|<1\), let \(E_N\) be increasing finite-dimensional spaces with dense union, and put
\[
F_N=E_N+TE_N+\operatorname{span}\{e,u\}.
\]
Write \(J:E_N\to F_N\) for inclusion, \(L=T|_{E_N}:E_N\to F_N\), and \(A_N=ee^*-Nuu^*\). Then
\[
\begin{aligned}
D_N(e,u)
&:=\min_{Y\succeq0\text{ on }E_N}
   \operatorname{tr}(A_N+JYJ^*-LYL^*)_+\\
&=\max_{\substack{0\preceq G\preceq I\text{ on }F_N\\L^*GL\preceq J^*GJ}}
   \big(\langle e,Ge\rangle-N\langle u,Gu\rangle\big).
\end{aligned}
\]
Indeed, for self-adjoint \(B\), \(\operatorname{tr}(B_+)=\max_{0\preceq G\preceq I}\operatorname{tr}(GB)\), attained by the positive spectral projection. The resulting payoff is continuous and affine in each variable, and the effect interval \(0\preceq G\preceq I\) is compact and convex. Sion’s minimax theorem therefore exchanges its maximum with the infimum over the positive cone. The term involving \(Y\) is \(\operatorname{tr}(Y(J^*GJ-L^*GL))\): its infimum is zero if the difference is positive, and is \(-\infty\) by scaling a rank-one \(Y\) along any negative direction otherwise. The primal infimum is attained because its objective is continuous and bounded below by
\[
\operatorname{tr}A_N+(1-\|T\|^2)\operatorname{tr}Y.
\]
Including \(TE_N\) matters: the constraint tests \(G\) on the actual vectors \(Tx\), not on \(P_{E_N}Tx\). Equivalently one can use effects on all of \(H\), since compression to \(F_N\) and extension by zero preserve the objective and all tested inequalities.

**Convergence with a primal certificate.** Let \(K=\overline{\{p(T)u:p\in\mathbb C[z]\}}\). For \(Q=P_{K^\perp}\), invariance of \(K\) gives \(QT=QTQ\), hence \(\|QTx\|\le\|T\|\|Qx\|\). Thus \(Q\) is dual feasible and \(Qu=0\), giving
\[
D_N(e,u)\ge \|Qe\|^2=\operatorname{dist}(e,K)^2.
\]

For the reverse bound, take a nonzero polynomial \(p(z)=\sum_{i=0}^d a_i z^i\). Set \(b=\sum_i|a_i|\), \(\alpha_i=|a_i|/b\), \(v_i=T^iu\), \(w=e-p(T)u\), and \(B=\sum_i\alpha_i v_iv_i^*\). For any real \(s>b^2\), form the positive finite-rank operator
\[
Y=s\sum_{i=0}^{d-1}\Big(\sum_{j=i+1}^d\alpha_j\Big)v_iv_i^*.
\]
Since \(Tv_i=v_{i+1}\), subtracting the shifted sum gives the exact identity
\[
Y-TYT^*=s(uu^*-B).
\]
Weighted Cauchy–Schwarz gives \(p(T)u\,(p(T)u)^*\preceq b^2 B\). Applying the same inequality to \(e=w+p(T)u\), with weights \(1-b^2/s\) and \(b^2/s\), yields
\[
ee^*\preceq \frac{s}{s-b^2}ww^*+sB.
\]
Consequently, for \(N\ge s\),
\[
A_N+Y-TYT^*\preceq \frac{s}{s-b^2}ww^*.
\]

To make the certificate feasible, use \(Y_N=P_{E_N}YP_{E_N}\). Then \(\|Y_N-Y\|_1\to0\): this follows term by term from \(P_{E_N}v_i\to v_i\) and \(\|xy^*\|_1=\|x\|\|y\|\). The effect formula above makes \(B'\mapsto\operatorname{tr}(B'_+)\) monotone and 1-Lipschitz in trace norm. Therefore
\[
D_N(e,u)\le
\frac{s}{s-b^2}\|e-p(T)u\|^2+(1+\|T\|^2)\|Y_N-Y\|_1.
\]
Taking \(N\to\infty\) first, then \(s\to\infty\), gives the polynomial approximation bound without needing a rate for \(P_{E_N}\to I\). The zero polynomial gives the bound \(\|e\|^2\) by taking \(Y=0\). Infimizing over polynomials proves
\[
\boxed{D_N(e,u)\downarrow\operatorname{dist}(e,K)^2.}
\]
Monotonicity follows from the dual: increasing \(N\) adds constraints and increases the penalty.

**Benchmark.** On \(\ell^2(\mathbb Z)\), take \(Te_j=r e_{j+1}\), \(0<r\le1\), \(e=e_0\), and \(u=e_1\). The projection \(Q\) onto the sites \(j\le0\) satisfies \(T^*QT=r^2P_{\{j\le-1\}}\preceq Q\), \(Qe=e\), and \(Qu=0\). Its dual value is one. The primal choice \(Y=0\) also has value one, so the optimum is exactly one at every horizon, including for the unscaled bilateral shift.

**What fails for general \(T\).** Fix a unit target \(e\). At each finite horizon take \(V_N=E_N+TE_N+\mathbb Ce\), choose a unit \(u_N\perp V_N\), and use \(G=P_{V_N}\). For \(x\in E_N\), \(\|GTx\|=\|Tx\|\le\|x\|=\|Gx\|\); also \(Ge=e\) and \(Gu_N=0\). Thus \(D_N(e,u_N)=1\) for *every* contraction. The \(u_N\) can be chosen orthonormal by additionally avoiding their finite predecessor span. Finite optimal values alone therefore do not distinguish operators.

For a nonempty norm-compact unit-vector budget \(C\), the precise conclusion is instead
\[
\inf_N\max_{u\in C}D_N(e,u)
=\max_{u\in C}\operatorname{dist}(e,K_T(u))^2.
\]
Indeed, the full-space dual gives \(|D_N(e,u)-D_N(e,v)|\le 2N\|u-v\|\) on the unit sphere. At the level of the left-hand side, the superlevel sets in \(C\) are nonempty, closed, and nested, so they have a common witness; pointwise convergence gives the equality. A positive value would make that witness’s cyclic subspace nonzero and proper. The trace optimization thus detects **ordinary invariance**, as intended, but I have no argument producing such a compact budget and positive value for an arbitrary \(T\).
