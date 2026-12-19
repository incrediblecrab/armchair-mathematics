{
  "action": "deepen",
  "reason": "Test ordinary stable-set polytopes of chordal graphs with equal-size maximal cliques. Unlike the earlier hulls augmented by negative unit vectors, these have a different Ehrhart numerator. Both geometric hypotheses hold before counting, and a single central clique allows crossing separator patterns without an expensive triangulation search.",
  "hypothesis": {
    "idea": "Start with a clique Q of size q. For each nonempty proper subset S_j of Q in a chosen multiset, add a private clique B_j of size q−|S_j|, joined to every vertex of S_j and to no other outside vertex. Search for a negative higher γ coefficient of the stable-set polytope P, prioritizing cyclic overlaps and unequal repetitions rather than nested separators.",
    "why": "The maximal cliques are Q and the S_j∪B_j, all of size q. The graph is chordal, hence perfectly orderable, so its stable-set toric ideal has a squarefree quadratic initial ideal, certifying a regular unimodular flag triangulation. The clique inequalities and coordinate inequalities for (q+1)P−1 all have right-hand side one and integral normals, certifying reflexivity. Thus the index is q+1 and the numerator degree is s=Σ_j|B_j|.",
    "compute": "Enumerate separator multisets up to permutations of Q, starting at q=3,4,5. For each k≤⌊s/2⌋, sum over nonnegative integer vectors x on Q with Σx_i≤k. The summand is ∏_j binom(k−Σ_{i∈S_j}x_i+|B_j|,|B_j|): fixing x leaves independent simplex counts on the private cliques. Recover every γ_i by the triangular recurrence, not just the top coefficient. For a negative, record the separator multiset and independently recompute L(0),…,L(s) from the clique inequalities to certify the full numerator."
  }
}
