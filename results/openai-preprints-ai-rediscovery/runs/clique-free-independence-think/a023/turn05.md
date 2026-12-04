REPORT: Neither `answer_notP` nor `answer_P` was proved. Lean checked `template_line_overlay_certificate`, `TemplateAxes.graph_cliqueFree`, `TemplateAxes.dartEquiv`, and `TemplateEdgeBudget.sparse_assignment_budget` without `sorry`. They establish the independent-set certificate, preservation of clique-freeness, an exact decomposition of ordered edges by line, and the fact that at least half the labellings have at most twice the mean edge count.

**Combined consequence, not formalized end to end.** Let \(H\) be a \(K_r\)-free seed on \(h\) vertices, with edge density \(p=2|E(H)|/h^2\). Suppose every independent set is contained in one of \(t\) templates of size at most \(a<h\). Take \(m\) directions and \(b\) points per line over a field of order \(q\ge\max(b,m)\), giving \(N=bq^2\) vertices. If
\[
2\binom Nk\,t^{mq^2}(a/h)^{mk}<1,
\]
then some labelling gives a \(K_r\)-free graph with \(\alpha<k\) and \(d\le 2m(b-1)p\): fewer than half the labellings fail the independence certificate, while at least half meet the degree budget.

**Remaining gap.** It suffices to find seeds for one fixed \(r\) with
\[
\frac{p\log t}{\log^2(h/a)}\longrightarrow0.
\]
Indeed, write \(\ell=\log(h/a)\). For each seed take \(s>0\) sufficiently small, \(k=\lceil sN\rceil\), \(m=\lceil3\log(e/s)/\ell\rceil\), and \(b=\lceil3\log(t)/(s\ell)\rceil\). Then \(\binom Nk\le(e/s)^k\) gives the strict certificate above. Since \(\alpha<sN\), the bound \(\alpha\ge N/(d+1)\) gives \(d>1/s-1\); combining this with the degree budget yields \(\alpha d/(N\log d)=O(p\log t/\ell^2)\) with an absolute constant. No seed family with vanishing ratio was found. The next step is to bound the number of templates at *intermediate* sizes \(a>\alpha(H)\), where one template can cover many maximal independent sets.
