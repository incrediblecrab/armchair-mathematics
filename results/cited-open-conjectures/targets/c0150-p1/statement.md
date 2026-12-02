> **Conjecture 2.11.** [5, Conjecture 1, Corollary 18] \(\operatorname{ps}(X_T(x))\) distinguishes trees.

- **Graphs (§2.2):** “A graph \(G\) is a pair \((V,E)\) consisting of a finite set \(V=V(G)\), the vertex set, and a finite set \(E=E(G)\), the edge set, consisting of 2-element subsets of \(V\). All graphs in this paper are simple, meaning they contain no loops or multiple edges.”
- **Proper colorings (Definition 2.4):** “A coloring of a graph \(G=(V,E)\) is a function \(\kappa:V\to\mathbb Z_{>0}\).” “A coloring \(\kappa\) is proper provided \(\kappa(u)\ne\kappa(v)\) whenever \(\{u,v\}\in E\).” “The set of proper colorings of \(G\) is denoted \(\mathrm{PC}_G\).”
- **Variables (§2.3):** “Let \(x=(x_1,x_2,\ldots)\) be an infinite sequence of commuting variables.”
- **Chromatic symmetric function (Definition 2.7):** “The chromatic symmetric function of a graph \(G=(V,E)\) is
  \[
  X_G(x)=\sum_{\kappa\in\mathrm{PC}_G}x^\kappa,
  \]
  where \(x^\kappa=\prod_{v\in V}x_{\kappa(v)}\).”
- **Principal specialization (Definition 2.9):** “The \(n\)th principal specialization of \(f\) is
  \[
  \operatorname{ps}_n(f):=f(1,q,q^2,\ldots,q^{n-1},0,0,\ldots),
  \]
  which is obtained by setting the variable \(x_i=q^{i-1}\), for \(1\le i\le n\) and \(x_j=0\), for all \(j>n\).”
- **Color convention under specialization (§2.3):** “For the chromatic symmetric function, the coefficient of \(q^i\) in \(\operatorname{ps}_n(X_G)\) counts proper \(n\)-colorings of \(G\) using colors \(\{0,1,2,\ldots,n-1\}\) having a total chromatic sum of \(i\).” “In this setting, we call the quantity \(\sum_{v\in V}\kappa(v)\) the weight or chromatic sum of the coloring \(\kappa\).”
- **Stable principal specialization (§2.3):** “The stable principal specialization of a symmetric function \(f\) is the limit of the \(n\)th principal specializations
  \[
  \operatorname{ps}(f)=\lim_{n\to\infty}\operatorname{ps}_n(f)=f(1,q,q^2,\ldots)
  \]
  in the sense that the coefficient of \(q^i\) in the sequence \(\operatorname{ps}_1(f),\operatorname{ps}_2(f),\ldots\) eventually becomes a constant for each \(i\ge0\).”
- **Usage of “distinguishes” (Conjecture 2.10):** “For all \(n\ge1\), if \(T\) and \(T'\) are trees with at most \(n\) vertices, then \(T\) and \(T'\) are isomorphic if and only if \(\operatorname{ps}_n(X_T(x))=\operatorname{ps}_n(X_{T'}(x))\). In other words, \(\operatorname{ps}_n(X_T(x))\) distinguishes trees with at most \(n\) vertices.”
