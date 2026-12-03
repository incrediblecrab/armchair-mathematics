{
  "action": "extremes",
  "reason": "A failure needs corank at least 5: a positive vertex z has corank at least 3 by Bruhat thinness, and z must be at least two ranks above x or it would itself be a detecting neighbor. The affine G₂ near miss has corank 7. Searching by corank targets this narrow gap without restricting tops to translations or coatoms.",
  "hypothesis": {
    "idea": "Test coranks 5–9 in the crystallographic rank-four path with bond labels (3,6,3) and commuting nonadjacent generators.",
    "why": "Two affine G₂ parabolics share its triple bond. This tests whether involving both outer generators can preserve a positive vertex two ranks above a zero base while eliminating all the longer detecting edges seen in affine G₂.",
    "compute": "Take J empty. Enumerate all full-support tops through length 16, retaining the top nine ranks below each top by downward covers. Recover every reflection edge within this truncation by single-letter deletions from one reduced word per vertex, retaining nonreduced products. Compute q_w(v) as the number of upward neighbors minus ℓ(w)−ℓ(v), since exactly ℓ(v) reflections lower v. Scan bases in increasing corank for q_w(x)=0, every upward neighbor regular, and a positive vertex above. For any hit, independently rebuild [e,w] and certify reduced words for x,z,w and the complete upward-neighbor defect list at x."
  }
}
