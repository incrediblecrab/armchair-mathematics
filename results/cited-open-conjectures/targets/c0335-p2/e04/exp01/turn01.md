REPORT:

**No frontier-only filling can be a counterexample.** For every full degree-\(\Delta\) ball \(S\) of height \(h\ge1\) and every feasible positive number of added leaves, consecutive filling \(C\) satisfies \(\rho(C)\le \rho(T)\) for every filling \(T\), including those with several partially filled parents. The comparison is symbolic, so increasing \(h\) or \(\Delta\) cannot reverse it. It does not settle the conjecture for trees outside this family.

**Exact sign computation.** Set \(z=\rho(C)>\rho(S)\), \(D=D_S\), \(R=(zI-D)^{-1}\), and \(G=(L_S+2I/z)^{-1}\). List the attachment sites \(u_i\) with repetitions. Eliminating \(S\) from \(zI-D_T\) gives the Schur complement
\[
M_T=A_T-\beta\mathbf1\mathbf1^{\mathsf T},\qquad
A_T=(z+2)I+2[G_{u_i u_j}],
\]
with the same \(\beta\) for every filling. Indeed, writing \(\tau=2\mathbf1-\deg_S\), the tree identity \(L_SD=\tau\mathbf1^{\mathsf T}-2I\) gives
\[
D+DRD=zDR=-2G+zG\tau\mathbf1^{\mathsf T}R.
\]
The last term is constant on frontier pairs by symmetry. Substitution of the old-to-new distance columns \(\mathbf1+De_{u_i}\) gives the displayed complement. Since \(A_T>0\), writing \(f_T=\mathbf1^{\mathsf T}A_T^{-1}\mathbf1\), singularity at \(C\) gives \(\beta f_C=1\). Thus **\(T\) wins exactly when \(f_T<f_C\)**.

To compute the sign, let \(p_j>0\) be the level-\(j\) pivot in leaf-to-root elimination of \(L_S+2I/z\). Completing squares gives each common level-\(j\) ancestor of \(u,v\) a contribution
\[
a_j=\frac1{p_j}\prod_{\ell=j+1}^{h}p_\ell^{-2}>0
\]
to \(G_{uv}\). Each ancestor therefore adds a rank-one block to \(A_T\). Rank-one inversion computes \(f_T\) from the frontier inputs \(m_u/(z+2)\): at each vertex of level \(j\), apply \(g_j(s)=s/(1+2a_js)\) to its input, summing child outputs to obtain the parent input. The root output is \(f_T\).

Let \(P_k(x)\) be the sum of the \(k\) smallest entries. Consecutive packing minimizes every \(P_k\) at the frontier. Each \(g_j\) preserves these inequalities: it is a positive mixture of truncations \(s\mapsto\min(s,t)\), for which the transformed sum is exactly \(\min_{0\le r\le k}(P_r(x)+(k-r)t)\). Grouping children also preserves the comparison: with \(b\) children per parent, the \(k\) smallest parent sums cover \(bk\) children, so their sum is at least \(P_{bk}\); consecutive sorted grouping attains that bound. The packed outputs remain sorted at every level. Induction to the root gives **\(f_C\le f_T\)**, the opposite of the strict inequality needed to win.

**Direct all-vertex certificate.** Take \((\Delta,h)=(3,2)\) and add two leaves, giving \(n=12\). Name the root children \(a,b,c\), and the children of \(a\) by \(u,v\). Attach both new leaves to \(u\) in \(C\), and one each to \(u,v\) in \(T\). In class order \((\text{root},a,\{b,c\},u,v,\text{children of }b,c,\text{new leaves})\), repeat each listed coordinate on its class. Direct distance multiplication gives
\[
\begin{aligned}
x_C&=(565,611,707,744,856,947,1000),&
\min_i[(67I-2D_C)x_C]_i&=106,\\
x_T&=(549,595,691,784,784,931,1000),&
\max_i[(67I-2D_T)x_T]_i&=-78.
\end{aligned}
\]
Both vectors are positive, so \(\rho(C)<67/2<\rho(T)\). Even splitting the two leaves between sibling parents loses strictly in this example.
