{
  "action": "team",
  "reason": "The C₂ search excluded most displacements, and the G₂ search sampled selected tops. Both gaps can be closed through a common length bound: affine rank-two balls grow quadratically. A third search should test whether the escaping neighbor in F₄ can be removed without also removing every positive vertex above x.",
  "hypothesis": {
    "idea": "Test three mechanisms in parallel: unrestricted displacement in affine C₂; asymmetric tops not obtained by short end trims in affine G₂; and insertion of the affine generator inside finite F₄ tops.",
    "why": "The rank-two searches can test all tops rather than guessing another family. For affine F₄, even long tops admit an exact search at bounded corank: q_w(v) equals the number of upward reflection neighbors below w minus ℓ(w)−ℓ(v), so nothing below v is needed.",
    "compute": "In C₂ and G₂ independently, take J empty and enumerate all tops through length 40, reporting the last fully completed length. In F₄, first scan all finite tops for zeros with exactly one positive upward neighbor and another positive vertex above them. Insert s₀ at interior positions of their reduced expressions, retain reduced tops, and scan their upper windows of corank 8. In every search, take the downward closure of the positive set, then remove the positives and all their lower reflection neighbors, including rank-skipping edges. For any survivor, independently certify reduced words for x,w, a positive z≥x, and exact degrees at x,z and every upward neighbor of x."
  }
}
