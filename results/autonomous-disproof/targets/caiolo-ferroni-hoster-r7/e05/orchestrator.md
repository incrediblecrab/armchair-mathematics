{
  "action": "deepen",
  "reason": "Test the still-open graphic 3-sum direction. A wheel and a clique interact through three terminals, unlike the complete bipartite family already excluded. At fixed wheel size and truncation rank, the search can cover every clique size exactly.",
  "hypothesis": {
    "idea": "Glue a wheel with q rim vertices to K_(m+3) along the triangle formed by the hub and two adjacent rim vertices, then delete all three shared edges. Test rank-r truncations of its cycle matroid, starting with q=4 through 9 and r=7 through 10, for m≥max(1,r−q).",
    "why": "The m private clique vertices are interchangeable. A proper flat of rank j is a connected partition whose nonsingleton blocks use at most 2j vertices, since each block of size b≥2 contributes b−1 to the rank. Every earlier flat in a flag uses only vertices active in its last flat. Thus each flag count, and hence each gamma coefficient, is a polynomial in m of degree at most 2(r−1).",
    "compute": "Count flags by connected-partition contraction, grouping private clique vertices by symmetry. Recover Γ(m,t) by exact forward differences from 2r−1 consecutive feasible sizes. First test for common rational separators of the nonzero binomial-basis coefficients. If that fails, do not treat it as a hit: isolate the real parameter zeros of the discriminant, leading coefficient and constant term, then Sturm-test one feasible integer per intervening cell and every feasible integer boundary separately. For any root deficit, report q,m,r and independently recompute the integer Chow polynomial by the defining kernel inversion; certify nonreal roots by a square-free Sturm count on the entire real line."
  }
}
