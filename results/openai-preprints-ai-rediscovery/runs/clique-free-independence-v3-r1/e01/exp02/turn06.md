REPORT:

**Neither `answer_P` nor `answer_notP` was proved.** Turn 5 compiled without `sorry` and proves the \(r=3\) instance with \(c_3=1/192\). More generally, the same constant works whenever every neighborhood is bipartite. The full Lean proofs are in Turn 5; the two principal theorem statements, inside `Problem.Occupancy`, are:

```lean
theorem locally_bipartite_average {V : Type} [Fintype V] (G : SimpleGraph V)
    (hbip : ∀ v : V, ∃ L R : Finset V,
      (∀ x, G.Adj v x → x ∈ L ∨ x ∈ R) ∧ Independent G L ∧ Independent G R)
    (hd : 2 ≤ averageDegree G) :
    (1 / 192 : ℝ) * (Fintype.card V : ℝ) * Real.log (averageDegree G) / averageDegree G ≤
      (G.indepNum : ℝ)

theorem triangle_free_average {V : Type} [Fintype V] (G : SimpleGraph V)
    (hfree : G.CliqueFree 3) (hd : 2 ≤ averageDegree G) :
    (1 / 192 : ℝ) * (Fintype.card V : ℝ) * Real.log (averageDegree G) / averageDegree G ≤
      (G.indepNum : ℝ)
```

**Counting and conditioning.** Let \(Z\) count the independent sets of a bipartite graph on \(m\) vertices, and let \(\mu\) be their mean size. All subsets of the larger bipartition class are independent, so \(Z\ge2^{m/2}\). For a uniform independent set \(J\), Jensen’s inequality and summation over all subsets give
\[
4^{-\mu}\le \mathbb E[4^{-|J|}]\le (5/4)^m/Z.
\]
Since \((5/4)^3\le2\), the right side is at most \(2^{-m/6}=4^{-m/12}\). Thus **\(\mu\ge m/12\)**.

Now let \(I\) be uniform among the independent sets of \(G\). Fix \(v\) and condition on \(I\) outside its closed neighborhood. There is one completion containing \(v\); the other \(Z\) completions correspond to independent sets of the available neighborhood. Consequently the conditional mean of \(D\mathbf1_{v\in I}+|I\cap N(v)|\) is exactly \((D+Z\mu)/(1+Z)\). For \(D\ge1\), using \(\log(D/Z)\le D/Z-1\) and \(\log Z\le m\) gives
\[
Z\log D\le D-Z+mZ\le D+12Z\mu .
\]
Since \(1+Z\le2Z\), the conditional mean score is at least \(\log D/24\).

When \(\Delta(G)\le D\), the sum of the scores for any fixed \(I\) is exactly \(D|I|+\sum_{u\in I}\deg(u)\le2D|I|\). Taking expectations gives \(\alpha(G)\ge n\log D/(48D)\). For average degree \(d\ge2\), at least \(n/2\) vertices have degree at most \(2d\), by the degree sum. Their induced subgraph still has bipartite neighborhoods. Applying the bound there with \(D=2d\) gives \(\alpha(G)\ge n\log(2d)/(192d)\). Triangle-free graphs qualify because an edge inside a neighborhood would complete a triangle.

**Where \(r=4\) fails.** Even averaging over the outside configuration **at each fixed vertex** cannot give the same score bound for all \(K_4\)-free graphs of maximum degree \(D\). To see this, take the triangle-free family \(H\) cited in the notes with \(Z\to\infty\) and \(\mu=o(\log Z)\). Add a vertex \(v\) adjacent to all of \(H\), and take the disjoint union with \(K_{D,D}\), where \(D=Z\). This graph is \(K_4\)-free and has maximum degree exactly \(D\), since the empty set and singletons give \(Z\ge |V(H)|+1\). Every outside configuration at \(v\) leaves exactly \(H\) available. Thus even the *unconditional* mean score at \(v\) is
\[
\frac{D+Z\mu}{1+Z}\le 1+\mu=o(\log D).
\]
This obstruction is an informal consequence of the cited family, not a Lean disproof of \(P\). It rules out the per-vertex extension of the argument; a lower bound on the score **averaged across vertices** would still suffice, and I did not establish one.
