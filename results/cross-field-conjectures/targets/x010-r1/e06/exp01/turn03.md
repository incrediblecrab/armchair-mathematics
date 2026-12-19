REPORT:

**The hypothesis holds for the clipped-apex polygon at \(\rho=3\): \(s_W(P,3)=L_S(P,3)=9502/7651\).** Two boundary-vertex hinges certify the upper bound on the whole polygon. This instance is not a counterexample to \(\Sigma\).

Write \(L=(-5/32,27/32)\) and \(R=(5/28,51/56)\) for the clip vertices. Of the 16 dictionary sites, five suffice. The table gives every positive mass and lists each positive cable once.

| Site | Mass | Cable to earlier site: conductance |
|---|---:|---|
| \(L\) | \(17288192/34544265\) | — |
| \(R\) | \(103936/1295205\) | \(L:237568/245925\) |
| \(T_L=(-3/2,-1/2)\) | \(53204/422991\) | \(L:851264/6062871\) |
| \(T_R=(3,-1/2)\) | \(560512/5439861\) | \(R:2242048/20464239\) |
| \(D=(-30/101,-2)\) | \(10201/53557\) | \(L:1958592/4873687\) |

Here \(T_L,T_R\) are side tangencies and \(K_L(D)=0\). Exact substitution gives \(\sum p_i=1\), zero residual in both components of (2.1) at all five sites, and \(A=B=9502/7651=:C\).

**Upper certificate.** Let \(\mathcal R(u,v)=(-v,u)\) and \(H_{h,z}(x)=\mathbf1_{\det(z-h,x-h)>0}\mathcal R(x-h)\). Pruning by the four positive cables left six candidate rays. Only \(L\to D\) and \(R\to E\), where \(E=(60/173,-2)\), are needed. Take \(\alpha=2525/7651\) and
\[
U(x)=\left(-\frac{6977}{7651},\frac{4376}{22953}\right)
-\frac12\mathcal R x
+\frac{20352}{38255}H_{L,D}(x)
+\frac{2544}{5465}H_{R,E}(x).
\]
Both hinge coefficients are positive, so \(U\) has nonnegative pair work.

For \(F=\alpha u^2+(1-\alpha)v^2+\Lambda x\cdot U(x)\), the two cuts form three cells. On the left and right triangles, respectively, the exact gaps are
\[
C-F=\frac{(1+u-v)(9502-2525u+5126v)}{7651},
\qquad
C-F=\frac{(2-u-2v)(2525u+2563v+4751)}{7651}.
\]
Each affine factor is nonnegative at all three vertices of its triangle. On the middle quadrilateral \(DERL\), \(F\) is convex: \(F_{uu}=2\alpha>0\) and \(\det(\nabla^2F/2)=1288317399/5853780100>0\). Its vertex values are at most \(C\). Independently, exact univariate maximization on all ten cell-edge traces, including both sides of each cut and every interior stationary point, gave maximum \(C\) on each trace. Thus (7.3) bounds every design by the value attained in the table.
