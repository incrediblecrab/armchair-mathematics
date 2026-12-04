REPORT: Neither `answer_P` nor `answer_notP` was proved. Lean checked `exclusive_filter_score` without `sorry`: for signed test-set weights and common vertex retention \(p\), some filtered subset attains at least the score obtained by assigning a test set \(s\) weight multiplier \(p^{|s|}\) if it meets every mask at most once, and zero otherwise.

Lean also checked `weighted_family_entropy`, `fractional_witness_link_entropy`, and `fractional_witness_root_budget`. The last gives the following bound. Let \(F\) be the independent sets of an unblocked neighborhood, and let \(q_v>0\) be lower bounds on the inclusion probabilities of a random independent set there. For every \(D>0\),
\[
(1+|F|)\log D\le D+2\sum_{S\in F}\sum_{v\in S}\log\frac{2}{q_v\log 2}.
\]

**Consequence, not formalized end to end:** In a \(D\)-regular graph, choose independent-set witnesses in each \(N(x)\) with positive marginals \(q_{xv}\). For a uniform independent set \(I\) of the graph, expose \(I\) outside \(N[x]\). There are \(1+|F|\) completions, exactly one containing \(x\). Restricting the witnesses to the unblocked vertices, dividing the displayed inequality by \(1+|F|\), and summing over roots gives
\[
n\log D\le D\,\mathbb E|I|+
2\sum_v\Pr(v\in I)\sum_{x\sim v}\log\frac{2}{q_{xv}\log 2}.
\]
It would suffice to bound the double sum by \(C_rD\,\mathbb E|I|\); no pointwise marginal bound is required.

**Remaining gap:** Even for \(r=4\), that weighted bound is missing. A concrete next step is to choose \(y\) uniformly in \(N(x)\) and use the independent witness \(N(x)\cap N(y)\). Its marginal at \(v\sim x\) is exactly \(|N(x)\cap N(v)|/D\). This gives bounded logarithmic cost on edges with codegree at least a fixed fraction of \(D\); the unresolved step is to supplement these witnesses or use thinning to control the occupation-weighted contribution of the remaining edges.
