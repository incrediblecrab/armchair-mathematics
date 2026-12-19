{
  "action": "deepen",
  "reason": "Test (10,3) at the predicted threshold 22. The earlier K22 exclusion required mirror symmetry; the rooted blue C5 reduction is lossless without it.",
  "hypothesis": {
    "idea": "Search for a maximal triangle-free blue graph on the 22 ordered vertices whose red complement avoids both orientations of the alternating P10.",
    "why": "Saturating blue preserves triangle-freeness and only deletes red edges. Every blue neighborhood is a red clique, so blue degree is at most 9. There must be a blue edge xy among the nonneighbors of 0: otherwise blue is bipartite and red has a clique of size at least 11. By maximality, x and y each share a blue neighbor with 0; those neighbors are distinct by triangle-freeness. This gives a blue C5 through 0.",
    "compute": "Run exact SAT over all 12 relative orders of the rooted C5, leaving its four nonzero positions free. Forbid blue triangles and both red P10 orientations; impose no mirror constraints or pruning dependent on the reported (9,3) result. For a model, output the blue edge list and independently count red hits in each orientation on all 646646 ten-subsets and blue triangles on all 1540 triples. Three zeros certify R_ref>22. If all branches are UNSAT, verify their proofs and record the K22 upper bound."
  }
}
