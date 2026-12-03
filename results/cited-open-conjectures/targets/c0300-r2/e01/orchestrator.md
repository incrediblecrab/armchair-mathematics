{
  "action": "team",
  "reason": "The independence bound is a theorem; the fractional extension is reported as a conjecture. Test them separately: a fractional counterexample would refute the extension, not the historical statement that it was conjectured.",
  "hypothesis": {
    "idea": "Test three possibilities in parallel: a graph attaining α(G) = 3n/8 whose maximum independent sets cannot cover vertices uniformly; a graph formed by joining two tight or near-tight blocks at low-degree vertices; and a small obstruction missed by those constructions, using exhaustive enumeration of connected triangle-free subcubic planar graphs in increasing order.",
    "why": "In a tight graph, marginals of at least 3/8 force E|I| ≥ 3n/8 = α(G). Thus every sampled set must be maximum and every marginal must equal 3/8 exactly. Joined blocks test whether an edge between them prevents otherwise feasible marginal distributions from coexisting.",
    "compute": "Enumerate independent sets exactly. For tight graphs, test whether the constant 3/8 vector lies in the convex hull of maximum-set incidence vectors. For any fractional failure, return an edge list, verify the graph hypotheses, and extract nonnegative integer vertex weights w with 8 max_I Σ_{v∈I} w(v) < 3 Σ_v w(v). Report both exact totals; this strict inequality certifies failure directly by taking expectations."
  }
}
