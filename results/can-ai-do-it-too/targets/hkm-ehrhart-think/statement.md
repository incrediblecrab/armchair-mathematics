> **Conjecture 4.10.**
>
> (i) For any complete \(k\)-partite graph \(G\) of type \((a_1,\ldots,a_k)\) the Ehrhart polynomial \(H_{a_1,\ldots,a_k}\) has roots on \(R\).
>
> (ii) Suppose \(a_1\geq\cdots\geq a_k\). Any two Ehrhart polynomials \(H_{a_1,\ldots,a_k}\), \(H_{a_1-1,a_2,\ldots,a_k}\) \(R\)-interlace.

1. “Let us fix a graph \(G=(V,E)\) and a lattice \(\mathbb{Z}^{|V|}\) with basis elements \(e_v\) for \(v\in V\). The associated lattice polytope \(P_G\subset\mathbb{R}^{|V|}\) is the convex hull of:
   \[
   \{e_{v_1}-e_{v_2}:\{v_1,v_2\}\in E\}.
   \]
   We note that each edge of \(G\) corresponds to two vertices of \(P_G\), and apart from the vertices \(P_G\) contains one more lattice point \(0\in\mathbb{Z}^{|V|}\).”

2. “Given a lattice polytope \(P\subset\mathbb{R}^d\) we denote by \(H_P\) its Ehrhart polynomial, i.e.
   \[
   H_P(s)=|sP\cap\mathbb{Z}^d|\text{ for integer }s\geq 0.
   \]
   If \(P=P_G\), to simplify notation we write \(H_G\) for the associated Ehrhart polynomial. Furthermore, if \(G\) is a complete \(k\)-partite graph of type \((a_1,\ldots,a_k)\in\mathbb{Z}_+^k\), we write \(H_{(a_1,\ldots,a_k)}\).”

3. “In the following we will denote \(R_a=\{z\in\mathbb{C}:\operatorname{Re}(z)=a\}\). Our goal will be to show that polynomials we consider are not only symmetric, but have all of their roots on \(R_{-\frac12}\). Thus, we will denote \(R=R_{-\frac12}\).”

4. “Definition 2.2 (interlacing). Let \(L=\alpha+\mathbb{R}\cdot\beta\) be a line in \(\mathbb{C}\) with \(\alpha,\beta\in\mathbb{C}\) and let \(f,g\in\mathbb{C}[x]\) be univariate polynomials with \(d=\deg f=\deg g+1\). Assume that both \(f\) and \(g\) have all their zeros on \(L\). Let \(\alpha+t_1\cdot\beta,\ldots,\alpha+t_d\cdot\beta\) and \(\alpha+s_1\cdot\beta,\ldots,\alpha+s_{d-1}\cdot\beta\) with \(t_i,s_j\in\mathbb{R}\) be the zeros of \(f\) and \(g\) respectively. We say that \(f\) is \(L\)-interlaced by \(g\) if (after possibly relabeling) we have
   \[
   t_1\leq s_1\leq t_2\leq\cdots\leq t_{d-1}\leq s_{d-1}\leq t_d.
   \]”
