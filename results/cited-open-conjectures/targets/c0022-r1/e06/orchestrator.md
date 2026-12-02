{
  "action": "deepen",
  "reason": "The earlier distance-union scan started from known distance-regular graphs. A realized association scheme need not itself be metric for a union of its relations to define a distance-regular graph. This gives a new search space without the realization problem that eliminated the formal covers.",
  "hypothesis": {
    "idea": "Search for an interior winner among distance-regular graphs obtained by merging relations of realized nonmetric schemes, especially orbital schemes of sporadic-group coset actions.",
    "why": "The search is small at low rank: in a rank-r scheme, adjacency can use at most r−5 relations if the diameter is at least five, since distances 2 through 5 each need a separate relation. Thus rank six requires only single relations, and rank seven adds only pairs.",
    "compute": "Start with ranks 6–12 in the Hanaki–Miyamoto catalogue and available ATLAS coset actions. Enumerate transpose-closed adjacency unions within the bound. Use intersection numbers to build distance layers and require constant inward, same-layer and outward neighbor counts on each layer. Deduplicate surviving arrays against earlier rounds. For each new array, isolate θ₁ and test both endpoint inequalities at the same interior index. Retain the scheme identifier and adjacency relations so any win specifies an explicit graph."
  }
}
