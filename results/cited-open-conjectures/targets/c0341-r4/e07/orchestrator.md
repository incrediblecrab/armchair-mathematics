{
  "action": "deepen",
  "reason": "The 123-vertex doubles have just one unit of slack: 11·56−5·123=1. Replacing a path shared by two faces can break their common coloring without changing the vertex count. A drop in α from 56 to 55 would suffice.",
  "hypothesis": {
    "idea": "Flip shared paths in the α=56 doubles. When two facial 13-cycles share exactly a d-edge path with degree-two interior and their remaining boundary is a simple cycle, delete the path and its interior. Join a different antipodal pair on that boundary by a fresh d-edge path inside the merged face.",
    "why": "The merged boundary has length 2(13−d), so the flip restores two 13-faces and preserves planarity and order. Unlike a tripod insertion, it imposes a constraint on a different pair of existing vertices; the old coloring need not extend.",
    "compute": "Enumerate nonisomorphic one-flip outcomes, rejecting nonsimple graphs and checking odd girth by parity-double-cover distances. Compute α exactly. At α=56, test whether any vertex lies in every or no maximum independent set: changing its unit weight to 0 or 2, respectively, already gives 5W>11A. Continue through distinct α=56 outcomes by further flips, prioritizing those with fewer maximum sets. For any hit, retain the seed and flip sequence, integer weights, and exact maximum-weight certificate."
  }
}
