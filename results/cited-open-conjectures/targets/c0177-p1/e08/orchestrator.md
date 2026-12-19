{
  "action": "deepen",
  "reason": "The three-edge census tested pairs of small fragments, and the Petersen substitution test required nonadjacent ports. Recursively joining three fragments around a triangle tests both gaps: short paths can cross two joins, and the resulting port constraints can propagate through arbitrarily many levels.",
  "hypothesis": {
    "idea": "A recursively assembled three-port fragment may be incompatible with Petersen minus one vertex, even though each of its constituent fragments is compatible with that same cap.",
    "why": "The three ports facing outward must work in one colouring that also satisfies all three internal joins. Testing the children separately against the cap does not establish that simultaneous condition.",
    "compute": "Start with a bare vertex carrying three ports, Petersen minus one vertex, and small census fragments with adjacent ports. Compose three disjoint fragments by joining them cyclically, using two ports of each and leaving its third exposed; test every port ordering. For each fragment retain the set of extendible coloured radius-two neighbourhoods of its three ports, preserving overlaps and coincident ports. This is exact: any new forbidden path has length at most three and uses a join edge, leaving at most two edges beyond that join. Deduplicate by this signature, retain a construction for each new type, and close each against the Petersen cap in all six orders. The bare vertex must reproduce Petersen as a positive control. For any other simple connected failure, output the expanded edge list and independently certify full-distance CNF unsatisfiability."
  }
}
