{
  "action": "deepen",
  "reason": "Ten faces is the first unresolved case at k=3. One coloring can certify many length vectors on the same core, so search for vectors not covered by earlier certificates rather than testing every nine-angulation separately.",
  "hypothesis": {
    "idea": "A ten-face nine-angulation may force incompatible overlaps among the color sets on its 16 branch vertices, even at the fractional target 7/3.",
    "why": "Scale the palette to mass 7 and each vertex set to mass 3. If two endpoint sets overlap in mass c, a path of length 2s extends exactly when 3−c≤s, and a path of length 2s+1 extends exactly when c≤s. Thus one rational branch assignment certifies every length vector satisfying those tests on all 24 edges, including zero lengths.",
    "compute": "For each ten-face cubic plane core, search integer dual lengths L≥0 with weighted degrees 9 and internal weight at most 9 on every triple and 18 on every five-set. For each uncovered vector, try branch triples first; if they fail, solve the exact rational LP on branch-subset masses. For either success, block every vector certified by its endpoint overlaps and continue. If the LP is infeasible, expand the graph, verify simplicity, planarity and odd girth, and extract integer vertex weights of total W. Report a counterexample only after an exact maximum independent weight A gives 3W>7A."
  }
}
