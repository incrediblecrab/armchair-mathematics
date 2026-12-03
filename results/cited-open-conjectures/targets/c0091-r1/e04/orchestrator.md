{
  "action": "deepen",
  "reason": "The pentagon census tested 93,546 caps against one opposite side: a pentagon. Joining two caps from that census lets both sides restrict the cut, and their compatibility can be tested exactly before solving any joined graph.",
  "hypothesis": {
    "idea": "Two individually four-feasible five-terminal caps have a terminal matching that excludes every four-colouring but admits an unrestricted colouring.",
    "why": "Record the colours at both ends of each of the five cut edges. Once these ten colours are fixed, every vertex’s neighbourhood condition can be checked on its own side. Thus the join admits four colours exactly when the two caps share a boundary pattern, up to a global colour permutation and reversal of the cut edges.",
    "compute": "Build four-colour boundary-pattern sets for the existing caps, retaining cap IDs and terminal orders. Start with the smallest sets. Index oriented partners by pattern: the union of the postings for one cap’s patterns gives exactly its compatible partners. For each missing partner, test the join with unrestricted equal-pair selection. On a hit, output both cap edge lists, the matching, a directly checked colouring, and an independently reproducible four-colour UNSAT certificate."
  }
}
