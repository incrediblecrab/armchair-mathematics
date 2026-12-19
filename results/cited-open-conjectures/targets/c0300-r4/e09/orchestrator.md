{
  "action": "deepen",
  "reason": "The reported census favors the fractional bound but does not prove it. Order 32 is the next order where equality in the independence theorem can force a fractional obstruction. A targeted search there starts from known tight 24-vertex cores rather than another full census.",
  "hypothesis": {
    "idea": "Find a tight 32-vertex graph with three vertices that every maximum independent set meets at most once.",
    "why": "Such a triple gives an exact separator: weight its vertices 3 and all others 2. Then W=67 and M≤25, so 8M≤200<201=3W. The triple contains a nonadjacent pair u,v by triangle-freeness. Since no maximum set contains both, deleting their closed neighborhoods must leave a tight 24-vertex graph: deleting at most seven vertices would leave an independent 10-set extendible by u and v.",
    "compute": "Start from every tight 24-vertex core, including disconnected unions of smaller tight components. Restore two disjoint four-vertex claws, allowing edges between their leaves and from leaves to core vertices. Prune by degree and triangle-freeness, then check planarity and α=12 exactly. Enumerate the maximum sets and test each third vertex with the two claw centers. For a hit, return the edge list, triple, and exact weighted maximum; a miss excludes only this order-32 triple obstruction."
  }
}
