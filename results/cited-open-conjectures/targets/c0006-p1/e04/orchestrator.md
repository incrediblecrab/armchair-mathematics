{
  "action": "deepen",
  "reason": "At (4,7), the 21-vertex colouring misses a counterexample by exactly one blue path. The quotient search ruled out keeping doubled vertices identical, but not changing their incident edges independently.",
  "hypothesis": {
    "idea": "The seed can be repaired by turning one edge of its unique blue AP₇ red and breaking the red MC₄ copies that this creates.",
    "why": "Every avoiding colouring must turn at least one of the six edges of 7–15–8–12–9–11–10 red. Branching on the first such edge covers every possible repair, not just those preserving the blocks.",
    "compute": "In each of the six branches, search all 210 individual edges with increasing Hamming distance from the seed. For each newly red MC₄ require at least one of its edges to be blue; for each newly blue AP₇ require at least one of its edges to be red. For a solution, output the seed-relative flip list and independently count forbidden copies on all 5,985 four-tuples and 116,280 seven-tuples. Counts (0,0) certify R_ord(MC₄,AP₇) ≥ 22. If local search fails, remove the distance bound; only checked UNSAT proofs for all six unrestricted branches establish equality at 21."
  }
}
