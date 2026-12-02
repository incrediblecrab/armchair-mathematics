{
  "action": "team",
  "reason": "The four regular families failed on edge-minimality. Reverse the search: require a Tutte obstruction for every edge deletion before testing extendability. Start at (ν,k,δ)=(16,4,10), where there are only five obstruction shapes, and allow irregular graphs.",
  "hypothesis": {
    "idea": "A counterexample may use different obstruction shapes for different edges. For each edge xy, seek a residual S containing x,y and a set U⊆S such that S−U splits into |U|+2 odd parts with xy the only edge between parts, and Sᶜ has a perfect matching.",
    "why": "This condition is necessary for a deletion witness in an extendable graph, not just a construction heuristic. Tutte's theorem gives the odd components after deleting xy and U. Restoring xy must reduce their count to at most |U|, so there were exactly |U|+2, with x and y in distinct odd components. Any even components can be absorbed into odd parts. At (16,4,10), the possible part sizes are exactly (3,5), (1,1,5), (1,3,3), (1,1,1,3), and (1,1,1,1,1): minimum residual degree two excludes (1,7).",
    "compute": "Run three tracks: (1) encode the five shapes in a symmetry-broken SAT search at (16,4), requiring a witness for every edge and complement maximum degree at most five; (2) apply the same shape generator at (20,5), screening vertex-transitive graphs by edge orbit without assuming edge-transitivity; (3) search irregular graphs formed by replacing vertices of small connected graphs with cliques or independent sets of unequal sizes, including orders below 4k. For every candidate, check p(Sᶜ)⇒p(S) on all residuals and return an adjacency list plus a verified deletion witness for every edge."
  }
}
