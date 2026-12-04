{
  "action": "deepen",
  "reason": "The k=6 lifts with a verified 106-vertex support of independence number 49 miss the certificate threshold by one: 6·106−13·49=−1. Gluing two along a facial 15-cycle gives a new exact test using just 15 boundary masks per face.",
  "hypothesis": {
    "idea": "Find two rooted lifts and a rim alignment for which at most nine independent rim 7-sets extend to support score 49 on both sides.",
    "why": "Each rim 7-set leaves exactly one edge uncovered. Let p count the jointly optimal 7-sets. Give unit weight to each support, to the rim, and to both endpoints of each of the p corresponding uncovered edges, adding weights on overlaps. Total weight is W=227+2p. An independent set scores at most 49+49+7+p−1: if it attains the first three maxima, it misses one counted edge. Hence 6W−13A≥10−p, strictly positive for p≤9.",
    "compute": "Encode each rooted face by a 15-bit mask of optimal gap positions; intersect pairs under every dihedral alignment. For a hit, output the glued graph and weights, verify simplicity, planarity and global odd girth, and compute A exactly by maximizing over all independent rim masks with the two sides priced separately. If every intersection has size at least ten, reuse those conditional prices to optimize the two support multipliers and rim weights by rational LP."
  }
}
