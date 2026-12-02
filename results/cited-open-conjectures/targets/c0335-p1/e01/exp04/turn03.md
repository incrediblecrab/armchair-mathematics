REPORT:

**The two-missing-cap hypothesis is ruled out.** Moving the caps apart within one root branch strictly **increases** the distance spectral radius: \(\rho(C)<\rho(T)\) for every \(b\ge2\), \(3\le a<R\), and \(1\le t\le a-2\). This family gives no counterexample; it does not settle the conjecture for other trees.

**Exact computation.** In the starting case \((b,R,a,t)=(2,4,3,1)\), both trees have 42 vertices and maximum degree 3. The rational separator is \(\rho(C)<447/2<\rho(T)\). Using the literal shortest-path matrices, with \(K_{uv}\) the depth of the common ancestor and \(F(q)=\det(qI-D)/\det(qI+2K)\), the exact values at \(447/2\) were
\[
F_C=\frac{296005148805572895944385223}{218650412283421122639967537023},
\qquad
F_T=-\frac{243485300265698238530243}{468967612616265060149907237}.
\]
All 660 comparisons for \(b\in\{2,3,4,8\}\), \(4\le R\le12\), and every admissible \(a,t\) had the same strict ordering, certified by rational separators. On the proposed \(b=2,\ a=R-1,\ t=a-2\) sequence, the gap shrank from \((0.48854,0.48856)\) at \(R=4\) to \((0.000005359,0.0000053592)\) at \(R=20\).

**Why the shrinking gap cannot reverse.** Let \(D\) now denote the *full* ball’s distance matrix, \(S_s\) the deleted leaves when the cap roots have common ancestor at depth \(s\), and \(m=b^{R-a}\). Put \(G=(qI-D)^{-1}\) and
\[
L_s(q)=\frac{\mathbf1_{S_s}^{\!T}G\mathbf1_{S_s}}{2m}.
\]
On \(0<q<\rho(D)\), this function has no pole: \(D=d\mathbf1^T+\mathbf1d^T-2K\), with \(d\) the depth vector and \(K\succeq0\), so \(D\) has only one positive eigenvalue. Moreover, \(L_s'=-\|G\mathbf1_{S_s}\|^2/(2m)<0\). Its zero is the pruned tree’s radius: at that radius, applying \(qI-D\) to the zero-padded Perron vector gives a nonzero constant times \(\mathbf1_{S_s}\), by transitivity on the deleted leaves.

It remains to compare \(L_t\) and \(L_{a-1}\) at the **same** \(q\). Write \(H=qI+2K\). The leaf-by-leaf block of \(G-H^{-1}\) is constant: its columns lie in the span of the radial vectors \(H^{-1}\mathbf1,H^{-1}d\), and it is symmetric. Thus only \(H^{-1}\) matters for the difference.

Attaching a regular height-\(h\) branch adds \(2\mathbf1\mathbf1^T\) to its local \(H_h\). By Sherman–Morrison this subtracts \(p_h=2z_h^2/(1+2A_h)\) from every leaf-pair inverse entry in that branch, where \(A_h=\mathbf1^TH_h^{-1}\mathbf1\) and \(z_h=(H_h^{-1}\mathbf1)_{\rm leaf}\). Crucially, \(p_h>0\): \(z_0=1/q\) and \(z_{h+1}=z_h/(1+2A_h)>0\). Separate child branches start as separate blocks, so a leaf pair receives this subtraction exactly at its shared nonroot ancestors. Within-cap terms therefore cancel, leaving the exact difference
\[
L_t(q)-L_{a-1}(q)=m\sum_{d=t+1}^{a-1}p_{R-d}>0.
\]
At \(q=\rho(C)\), \(L_{a-1}=0\) but \(L_t>0\). Since \(L_t\) is strictly decreasing, its zero \(\rho(T)\) lies strictly above \(\rho(C)\).
