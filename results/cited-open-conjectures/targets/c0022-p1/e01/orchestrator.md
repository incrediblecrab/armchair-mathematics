{
  "action": "swarm",
  "reason": "Diameter 5 is the first possible failure. Search known graphs in increasing diameter while separately testing unbounded families and looking for a recurrence inequality that rules out failures.",
  "hypothesis": {
    "idea": "Prioritize realized distance-regular graphs whose first cosine sequence drops sharply in the last two layers.",
    "why": "Writing D_j = 1-u_j(θ₁), an interior distance i beats both endpoints exactly when i²D_r > r²D_i for each r in {d−1,d}. A late drop in the cosines favors both inequalities; a tie at either endpoint is not a counterexample.",
    "compute": "Sweep catalogued intersection arrays of realized graphs, and independently test antipodal covers, bipartite doubles, and classical families. For each candidate, identify θ₁ as the second-largest root of the intersection matrix, compute its cosines by the three-term recurrence, and certify both strict signs by exact algebraic arithmetic. Record the graph construction, not just a feasible array."
  }
}
