> Another open problem is whether general additive mixed-manna instances always admit one allocation that is exact TPROP1 at every prefix in our fully informed temporal model, where the same item may be a good for some agents and a chore for others. At each prefix, an agent’s utility must reach 1/n of her utility for all items in that prefix after at most one hypothetical correction: adding a positively valued outside item or removing a negatively valued owned item. Temporal mixed manna has been studied for TEF1 under structural restrictions [18], and the two-agent case admits TEF1 [25, Theorem D.2] and hence TPROP1. If such TPROP1 allocations always exist for n ≥ 3, can they be computed in polynomial time?

- “There are \(n \ge 2\) agents, indexed by \([n] = \{1, \ldots, n\}\). The \(m \ge 0\) indivisible items \(g_1, \ldots, g_m\) arrive one at a time in this order. Before allocation begins, the planner knows the entire sequence and all agents’ values or costs. A recipient map \(a : [m] \to [n]\), where \([0] = \varnothing\), assigns \(g_t\) irrevocably to agent \(a(t)\) upon arrival.”
- “For \(0 \le t \le m\), let \(G_t = \{g_1, \ldots, g_t\}\) denote the set of items in the first \(t\) arrivals. At this prefix, agent \(i\) holds the bundle
  \[
  A_i(t) = \{g_s : s \le t, a(s) = i\}.
  \]
  We seek a single map \(a\) whose cumulative allocation \((A_1(t), \ldots, A_n(t))\) satisfies the required fairness inequalities for every agent at every prefix \(0 \le t \le m\).”
- “For goods, agent \(i\) has a nonnegative additive valuation \(v_i\): for a set \(S\) of items, \(v_i(S) = \sum_{g \in S} v_i(g)\), with each \(v_i(g)\) finite and nonnegative. For chores, she has a finite nonnegative additive cost function \(c_i\) with the analogous convention. Empty sets have value and cost zero. Throughout the paper the maximum of an empty set of nonnegative item values or costs is defined to be zero.”
- “Definition 2.1 (Temporal proportionality up to one item). For goods and \(\alpha \in [0,1]\), an allocation is \(\alpha\)-TPROP1 if, for every agent \(i\) and every prefix \(t\),
  \[
  v_i(A_i(t)) + \max_{g \in G_t \setminus A_i(t)} v_i(g) \ge \alpha \frac{v_i(G_t)}{n}. \tag{1}
  \]
  For chores and \(\beta \ge 1\), an allocation is \(\beta\)-TPROP1 if, for every agent \(i\) and every prefix \(t\),
  \[
  c_i(A_i(t)) - \max_{g \in A_i(t)} c_i(g) \le \beta \frac{c_i(G_t)}{n}.
  \]
  The factor-one case is called exact TPROP1.”
- “All one-item repairs are hypothetical and are evaluated using agent \(i\)’s values or costs. For goods, TPROP1 adds an outside good, whereas TEF1 removes a good from the comparison bundle; for chores, both remove a chore from the agent’s own bundle.”
