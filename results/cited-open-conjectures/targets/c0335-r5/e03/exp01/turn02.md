REPORT: **Consecutive filling is the unique minimizer, up to rooted isomorphism, for the entire fixed-core family.** The ancestor-block coefficients are strictly positive at every depth, and the packing comparison holds at every branch. Thus no counterexample to the paper’s conjecture can come solely from redistributing the last level of a full core. This does not settle the conjecture for trees with a different core.

**Exact computation.** For \(\Delta=3\) and core depth \(h=3\), all **1,746** nonpacked rooted occupancy classes had strictly larger distance spectral radius than the packed tree with the same leaf count. The closest rival had \(n=44\). In lexicographic order on the 12 attachment sites, \(C\) has eleven 2s followed by a 0; \(R\) has two 1s followed by ten 2s. Using \(x=D^{32}\mathbf1\) separately for each tree and taking the extreme ratios \((Dx)_i/x_i\) gives the exact outward bound
\[
\frac{11957989}{10^8}\le \rho(R)-\rho(C)\le\frac{11957990}{10^8}.
\]

**Ancestor coefficients.** Let \(z=\rho(C)\), with at least one added leaf, so \(z>\rho(D_K)\). For each nonroot vertex \(v\), let \(U_v\) be its descendant attachment sites. Define
\[
a_h=1+\frac2z,\qquad
a_d=\Delta+\frac2z-\frac{\Delta-1}{a_{d+1}}\quad(1\le d<h).
\]
Then the proposed decomposition holds exactly:
\[
 B=bJ-\sum_{v\ne\mathrm{root}}c_{|v|}\mathbf1_{U_v}\mathbf1_{U_v}^{T},
 \qquad
 c_d=\frac{2}{a_d}\prod_{j=d+1}^{h}a_j^{-2}>0 .
\]
Indeed, \(a_d>1\) by backward induction. The constant \(b\) is the positive entry of \(B\) between sites in distinct root branches.

To derive the formula, write \(D=D_K\), \(R=(zI-D)^{-1}\), and \(H_{uv}=\operatorname{depth}(\operatorname{LCA}(u,v))\). Since \(D+DRD=z^2R-zI\), expanding \(V\) shows that \(B\) differs from \((z^2R-zI)_{P,P}\) by a multiple of \(J\): the cross terms are constant on the bottom level. We can also replace \(R\) there by \(Q=(zI+2H)^{-1}\) up to a multiple of \(J\). In fact \(R-Q=R(D+2H)Q\), where \(D+2H=\ell\mathbf1^T+\mathbf1\ell^T\) for the depth vector \(\ell\), and both resolvents preserve level-constant vectors.

On nonroot vertices, \(H^{-1}\) is the root-grounded Laplacian \(L\): \(H\) is the Gram matrix of the root-path edge indicators, whose inverse transformation takes parent-child differences. Thus \(z^2Q-zI=-2(L+2I/z)^{-1}\) on those vertices. With \(x_{\rm root}=0\), its underlying quadratic form factors as
\[
 x^T(L+2I/z)x
 =\sum_{v\ne\mathrm{root}}a_{|v|}
 \left(x_v-\frac{x_{\operatorname{parent}(v)}}{a_{|v|}}\right)^2 .
\]
Inverting this triangular change of variables gives a contribution \(a_d^{-1}\prod_{j>d}a_j^{-2}\) to a bottom-site pair for each shared ancestor at depth \(d\), yielding the displayed \(c_d\).

**Why packing wins.** Put \(u_p=\sqrt{k_p}\), and let \(u_U\) be \(u\) restricted to a block and zero elsewhere. The Schur comparison matrix is
\[
 A-buu^T,\qquad A=(z+2)I+\sum_U c_{|U|_*}u_Uu_U^T,
\]
where \(|U|_*\) denotes the block’s depth. Since \(A\) is positive definite, a rival beats \(C\) exactly when \(bS<1\), where \(S=u^TA^{-1}u\); for \(C\), \(bS=1\). To compute \(S\), start each site at \(k_p/(z+2)\), sum child responses, and apply \(\phi_c(s)=s/(1+cs)\) at each nonroot block. This follows from the rank-one inverse formula. The root just sums.

The key is a **two-block inequality**, not an assumption that the packed response is globally concave. For a block of capacity \(L\), its minimum response \(F\) satisfies
\[
 F(i)+F(j)\ \ge\ F(\min(L,i+j))+F(\max(0,i+j-L)).
\]
At a site this follows from concavity of \(\phi_{c_h}(k/(z+2))\). Inductively, the inequality lets two partially filled children be replaced by one full or empty child without increasing their sum. Thus for \(t\) identical children the minimum before the parent penalty is
\[
 E(m)=\lfloor m/L\rfloor F(L)+F(m\bmod L).
\]
Extending this formula to all \(m\ge0\), the child inequality applied to the two remainders gives \(E(i)+E(j)\ge E(i+j)\), including when the remainders carry. For \(i+j>tL\), \(E(i+j)=E(tL)+E(i+j-tL)\). So \(E\) satisfies the same two-block inequality at capacity \(tL\).

Finally, applying the increasing, strictly concave \(\phi_c\) preserves the inequality: packing lowers the smaller argument, raises the larger one, and does not increase their sum. The comparison is strict for two interior occupancies because \(E\) is strictly increasing. This closes the induction. Every minimizing branch therefore has at most one partially filled child, recursively: precisely consecutive filling up to child permutations. Hence every nonpacked rival has \(bS>1\) and \(\rho(R)>\rho(C)\).
