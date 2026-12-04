{
  "action": "deepen",
  "reason": "The 126 unresolved disk–boundary cases offer a test beyond the exhausted icosahedral neighborhoods. Two disks glued along a labeled rim admit a fractional coloring at the target exactly when they admit the same probability law on rim independent sets.",
  "hypothesis": {
    "idea": "At k=2, two of the larger heptagonal disks, glued with a suitable rotation or reflection, may have incompatible fractional rim laws while preserving odd girth at least 7.",
    "why": "A C₇ rim has only 29 independent sets. At vertex marginal 2/5, its expected occupancy is 14/5, so at least 4/5 of the law must lie on triples. Different interiors may constrain that mass incompatibly. A missing integral precoloring alone does not establish incompatibility.",
    "compute": "Start with the 126 unresolved cases. For each disk pair and relative rim symmetry, skip pairs sharing a labeled (5:2) boundary coloring and reject gluings with a 3- or 5-cycle, including cycles crossing the seam. For each survivor, solve a rational LP over independent-set distributions on the two disks: require every vertex marginal to equal 2/5 and match all 29 labeled rim probabilities. If infeasible, return the explicit glued graph and planar embedding, verify its odd girth, and extract nonnegative integer vertex weights of total W with independently computed maximum independent weight A satisfying 2W>5A."
  }
}
