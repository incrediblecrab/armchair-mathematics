{
  "action": "deepen",
  "reason": "The (10,5,40) near-witness gives ten avoiding 39-vertex cores: deleting any vertex of the common red clique destroys both forbidden embeddings. For each core, every possible one-vertex repair can be tested exactly by 2-SAT, without retaining the block or rank-threshold restrictions.",
  "hypothesis": {
    "idea": "One of these cores, or an avoiding 39-vertex core reached by relocating and recoloring one vertex, extends to a counterexample at 40.",
    "why": "Fix an insertion gap and use one Boolean variable per new incident edge. Every forbidden copy must contain the inserted vertex. Its degree in either target is at most two, so forbidding that copy requires a clause of width at most two.",
    "compute": "Test all ten deletions and all 40 insertion gaps. Solve lazily: check each candidate coloring for both red orientations and for a blue increasing five-vertex path with a blue closing edge; for each copy found, add the clause requiring at least one of its new incident edges to change color. If all 400 instances are UNSAT, generate distinct avoiding cores by deleting and reinserting a vertex at order 39, then repeat. For any success, return explicit color-row masks and independently computed exact counts for all three forbidden patterns."
  }
}
