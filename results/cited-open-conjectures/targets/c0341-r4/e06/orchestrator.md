{
  "action": "deepen",
  "reason": "A complementary tripod adds exactly 11 vertices. Starting from a 123-vertex double with α=56, any number of tripod insertions can therefore preserve the one-unit slack 11α−5|V|=1. Saving just one independent vertex across the whole construction would give a counterexample. Nested insertions are not covered by the one-layer coloring result.",
  "hypothesis": {
    "idea": "Nested tripods with two even arm lengths and one odd arm length can suppress maximum independent sets that survive a single layer. Such a tripod contributes only four new independent vertices when all three anchors are occupied, but can contribute six when both even-arm anchors are vacant. Choose child anchors to penalize those six-vertex extensions.",
    "why": "The competing gains of four and six explain why targeting one maximum set is insufficient. Conditioning on the full facial mask tracks both effects exactly, including whether a previously suboptimal set becomes optimal.",
    "compute": "Start with a reported 123-vertex, α=56 double. For each rooted patch, tabulate its maximum interior independent-set size for each of the 521 independent boundary masks. Compose three child tables by maximizing over independent assignments on the parent rim and tripod, counting shared vertices once. Search depth-two patches first, allowing child anchors inside the new arms; retain distinct tables and combine patches on different faces. After t insertions the exact unit-weight success threshold is α≤55+5t. For any hit, output the base gluing and ordered anchor triples, verify planarity and odd girth, and independently recompute α."
  }
}
