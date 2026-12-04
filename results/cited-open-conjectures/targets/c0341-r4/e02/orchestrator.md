{
  "action": "deepen",
  "reason": "At k=5 the 68/31 double misses 11/5 by only 1/155. Re-pairing the old caps is exhausted, but changing path lengths can shrink their feasible seam polygons. Searching for disjoint polygons tests the exact obstruction, not just failure of one coloring.",
  "hypothesis": {
    "idea": "Two independently modified copies of the 68/31 cap, glued with a quarter-turn, may retain odd girth 13 while forcing incompatible square-seam deficits.",
    "why": "Shortening a private path by two preserves its parity and can only tighten its endpoint-overlap constraint. Compensating by lengthening a different path can preserve odd girth. Start with identical modified caps: by convexity, a seam polygon meets its coordinate swap exactly when it meets x=y. Distinct caps need the full intersection test.",
    "compute": "Fix k=5, the unit seam and the cap edge. Search parity-preserving length changes outward from the control, prioritizing two-edge trades of −2 and +2. Enforce odd-cycle length at least 13 on the glued core, counting both copies' path lengths. For each cap use a rational LP on subsets of its 12 core vertices: total mass 11, vertex masses 5, and endpoint overlap z satisfying 5−z≤s on paths of length 2s and z≤s on paths of length 2s+1. Match the two seam deficits after rotation. A feasible witness also rules out every same-parity length assignment for which its overlap inequalities still hold; use that to prune. For an infeasible pair, expand the graph, verify planarity and odd girth, and extract integer vertex weights of total W with exact maximum independent-set weight A. Report a counterexample only if 5W>11A."
  }
}
