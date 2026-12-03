{
  "action": "deepen",
  "reason": "At (23,2,2), two distinct products tie. Their exclusive parts are each internally compatible, so a failed matching between them would give an explicit counterexample, not merely a gap in an upper bound.",
  "hypothesis": {
    "idea": "Use both optimal products as anchors for an exact cover of the shifted profiles at (23,2,2). Let A require at least 6 of the first 10 points and at most 5 of the last 12; let B require at least 7 of the first 12 and at most 4 of the last 10.",
    "why": "Both products have size 1,224,392. Conditioning on points 11–13 gives |A∩B|=867,728, leaving 356,664 sets on each exclusive side. Any incompatible-group cover proving this benchmark must use every positive-cost group to cover weight from both products.",
    "compute": "Run a weighted bipartite flow on conflicting profile pairs between A\\B and B\\A, using profile multiplicities as capacities. If the flow is below 356,664, extract a Hall-deficient S⊆B\\A and output (A\\N(S))∪S, verifying its size and both pairwise minima. If the flow saturates, use the matched pairs and common-anchor singletons as initial groups; allow rematching while adding mutually conflicting outsiders. A full cover at cost 1,224,392 certifies equality. A stalled cover is inconclusive."
  }
}
