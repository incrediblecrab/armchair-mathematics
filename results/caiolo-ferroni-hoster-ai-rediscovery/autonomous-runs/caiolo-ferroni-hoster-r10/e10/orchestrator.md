{
  "action": "deepen",
  "reason": "The two-plane exclusions stop just before the case where the intersection contains a line. That case has a useful search advantage: with both plane restrictions fixed, optional coplanarities can change the dual polynomial, and their compatibility can be checked exactly.",
  "hypothesis": {
    "idea": "A rank-four matroid covered by planes A and B sharing a line L may lose real-rootedness when selected long lines of A and B that avoid L are made coplanar. Test the duals on 14–30 points, starting with asymmetric plane restrictions.",
    "why": "Lines from opposite planes through the same point of L are forced to be coplanar. By contrast, joining lines ℓ⊂A and m⊂B that both avoid L replaces all planes ℓ∪{b} for b∈m and m∪{a} for a∈ℓ by one plane ℓ∪m. Each such move has an additive effect on the plane-incidence signature used to compute Γ.",
    "compute": "For fixed A and B, use one binary variable per optional join. For each line and each opposite point, allow at most one selected neighbor containing that point; this prevents two joins from consuming the same line-plus-point plane. Minimize the sign-adjusted Γ at each previous rational separator over these selections. For any lost separator, reconstruct the planes, verify that every noncollinear triple spans exactly one plane, and recompute H* on the actual dual flats via DH*=V. Report a counterexample only if an exact Sturm count falls short of the square-free degree."
  }
}
