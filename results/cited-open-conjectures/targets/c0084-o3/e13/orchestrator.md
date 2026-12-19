{
  "action": "deepen",
  "reason": "The evidence favors the assertion, but affine B₃ has an infinite family with just two detecting neighbors. The reported interval formula covers all 288 axial families, while the all-parameter lookup test covered only 24. This gap can be tested without a length cutoff.",
  "hypothesis": {
    "idea": "Changing the finite factor h in w = t_(nv)h may eliminate both detectors while leaving a positive vertex above a zero-defect base.",
    "why": "The known detectors lie in the same mirror direction. Changing h can alter both mirror-index ranges, but losing the old detectors matters only if no new detector appears.",
    "compute": "For the remaining 264 axial families, use the support inequalities and nine mirror-direction counts to search over all n ≥ 3 for x ⋖ y → p ≤ w with q_w(x) = q_w(y) = 0, q_w(p) > 0, and no positive upward reflection neighbor of x. This cover obstruction is equivalent to failure. For any hit, set J = ∅ and independently verify the explicit w,x,p and the degree of every upward neighbor of x by reduced-word subword enumeration."
  }
}
