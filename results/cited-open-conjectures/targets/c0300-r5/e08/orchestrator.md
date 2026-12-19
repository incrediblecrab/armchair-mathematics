{
  "action": "deepen",
  "reason": "The evidence supports the independence bound and has not refuted the fractional conjecture. A three-edge cut offers a new exact test: if a patch must select a majority of its three ports more than half the time, two mirrored copies cannot both meet the required marginals. A violation would refute the conjecture, not its attribution to HT06.",
  "hypothesis": {
    "idea": "Delete a vertex from a triangle-free cubic plane graph to form a patch P whose three ports are the deleted vertex's neighbors. Join P to its mirror by matching corresponding ports. The resulting graph is planar, cubic, and triangle-free.",
    "why": "In every independent set of the double, at most one copy can select two or more ports: any two majorities share a matched port index. Thus a 3/8-marginal law on the double would induce such a law on at least one copy with majority probability at most 1/2.",
    "compute": "For each vertex orbit of the existing cubic parents and facial-tripod descendants, minimize the majority probability over patch laws with every vertex marginal at least 3/8. Test strictly against 1/2 using rational arithmetic; equality is not a violation. For a strict hit, publish the doubled edge list, extract nonnegative integer vertex weights from the dual, and independently maximize their weight over independent sets to verify 8α_w < 3w(V)."
  }
}
