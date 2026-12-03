{
  "action": "deepen",
  "reason": "At (5,7), keep the nine type classes but free both their order and the colours between nonadjacent types. The edge bound limits those free choices to at most 12 extra blue edges, regardless of how many vertices they touch. This tests beyond the exhausted three-vertex repairs.",
  "hypothesis": {
    "idea": "A 27-vertex avoider has three vertices of each type modulo 9, with all edges within a type or between cyclically adjacent types blue. Some nonadjacent-type edges may also need to be blue.",
    "why": "The template forces 108 blue edges. Since an avoider needs at least 231 red edges out of 351, at most 12 of the remaining 243 edges can be blue. The four-path minimizers cannot be repaired by adding blue edges alone, so search for a type order with zero forced blue paths before choosing those extra edges.",
    "compute": "Normalize the last type to 0 by relabelling, without reversing vertex order. For each three consecutive types, precompute which of the 1,680 words with multiplicities (3,3,3) avoid a forced standard AP₇. Generate full orders subject to these projection filters, rejecting a prefix when any projection has no allowed completion. For each surviving order, check all forced blue paths, then start with every optional edge red. Branch on turning one edge of a surviving red MC₅ blue; prune on a blue AP₇, more than 12 flips, or more edge-disjoint red cycles than flips left. Verify any witness by publishing its word and flips and counting hits on all 80,730 five-subsets and 888,030 seven-subsets. Exhaustion excludes only this template."
  }
}
