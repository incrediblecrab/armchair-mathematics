{
  "action": "extremes",
  "reason": "The quoted statement reports a theorem and a conjecture. A graph with χ_f(G) > 8/3 would refute the conjectured extension, not its attribution. The most constrained place to look is among graphs attaining α(G) = 3n/8.",
  "hypothesis": {
    "idea": "A tight graph may have maximum independent sets that cannot cover every vertex with marginal probability exactly 3/8.",
    "why": "Marginals of at least 3/8 imply E|I| ≥ 3n/8 = α(G). Equality forces every sampled set to be maximum and every marginal to equal 3/8.",
    "compute": "Enumerate connected triangle-free subcubic planar graphs at n = 8, then 16. Compute α exactly and, for each tight graph, test whether the constant 3/8 vector lies in the convex hull of its maximum-set incidence vectors. For any failure, return the edge list and nonnegative integer vertex weights w; certify 8 max_I w(I) < 3 w(V) by enumerating all independent sets, not just maximum ones."
  }
}
