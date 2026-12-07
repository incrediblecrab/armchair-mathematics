{
  "action": "deepen",
  "reason": "The clipped-apex quadrilateral has an exact dictionary value, 9502/7651, but the sliding-star test covers only one graph topology. Complementary slackness can narrow the search for an unrestricted certificate without assuming that a particular dictionary dual extends.",
  "hypothesis": {
    "idea": "At ρ=3, the clipped-apex value is certified on the whole polygon by an affine monotone field plus boundary-vertex rotation hinges.",
    "why": "Every positive cable of an optimal dictionary design must have zero pair work in an optimal dual. Since each hinge contributes nonnegative work separately, discard any hinge that separates the endpoints of such a cable with strictly positive work. This pruning applies to every dual in the proposed class.",
    "compute": "Recover an exact optimal primal on the 16-site dictionary. Start with hinge rays from vertices through dictionary sites, prune by cable work, and solve jointly for the remaining nonnegative hinge coefficients, the affine field, and α∈[0,1]. Bound αu²+(1−α)v²+U·Λx by 9502/7651: each cell quadratic is subharmonic, so check both traces on every cell edge, including interior stationary points of the edge quadratics. If this field search fails, use the violating segments to place two movable sites simultaneously and reoptimize the full augmented LP. Count only an exact feasible design with both moments strictly above 9502/7651 as a counterexample."
  }
}
