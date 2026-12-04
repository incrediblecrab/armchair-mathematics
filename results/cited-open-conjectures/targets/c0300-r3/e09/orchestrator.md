{
  "action": "deepen",
  "reason": "A three-edge cut gives a joint obstruction that pairwise overlap tests miss: if each side selects at least two of its three ports, some joining edge has both ends selected. This yields an exact test on one piece before constructing the joined graph.",
  "hypothesis": {
    "idea": "Find a triangle-free subcubic planar piece H with three distinct cofacial ports of degree at most two such that every independent-set distribution with all vertex marginals exactly 3/8 selects at least two ports with probability greater than 1/2. Join H to its mirror by matching corresponding ports. The join is planar, triangle-free and subcubic, but the two events of selecting at least two ports are disjoint, so it cannot attain marginal 3/8.",
    "why": "Let K be the number of selected ports. Since E[K]=9/8 and K=2·1[K≥2]+1[K odd], the obstruction is equivalent to max P(K odd)<1/8. The strict threshold matters: equality is compatible with a coloring. Thinning lets us impose exact marginals without excluding any fractionally colorable graph.",
    "compute": "Screen cofacial port triples beyond the previously tested punctured-core types, including nontight pieces. For each, maximize P(K odd) over independent-set distributions with exact 3/8 marginals; on tight pieces only maximum sets are needed. Check any strict hit by rational LP, then output the mirrored join's edge list and nonnegative integer weights w verifying 8·max_I w(I)<3·w(V) by exact weighted independence computation. If the marginal LP itself is infeasible, certify H directly."
  }
}
