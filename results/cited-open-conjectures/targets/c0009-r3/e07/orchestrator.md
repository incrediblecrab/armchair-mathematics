{
  "action": "deepen",
  "reason": "At (8,4), the K_24 seed misses a counterexample on just one eight-set. Reordering is exhausted, but edge repair is not. Every repair falls into one of 13 explicit branches, so the search need not guess where to start.",
  "hypothesis": {
    "idea": "The cut-0 seed with {3,13,20} deleted admits a sparse edge repair that destroys both red traversals on S without creating a blue perimeter.",
    "why": "The two red paths on S share four edges and have three private edges each. Every repair must turn blue either one shared edge or one private edge from each path: four singleton branches and nine pair branches. For each forced-blue pq with p<q, every i in G and j in E requires at least one of ip, qj, ij to turn red. At flip budget four, a singleton branch therefore has only one candidate: flip pq and all three qj edges.",
    "compute": "Search the 13 branches by increasing total flip budget from four, leaving all 276 host edges eligible. Seed each branch with the G-by-E clauses. Whenever a candidate has a forbidden red traversal or blue perimeter, add the clause forbidding that exact monochromatic edge pattern and re-solve. For a survivor, publish its flip list and independently count both red orientations over all 735471 eight-sets and blue perimeters over all 10626 four-sets. Three zero counts certify R_ref >= 25 against the predicted 24. If none survives, report only the largest fully excluded flip radius."
  }
}
