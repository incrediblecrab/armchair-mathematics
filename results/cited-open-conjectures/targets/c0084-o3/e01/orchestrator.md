{
  "action": "team",
  "reason": "A parabolic failure would already be a full-flag failure for the same x,w. Since w is coset-maximal, [e,w] is a union of right W_J-cosets. Thus ty ≤ w iff tyu ≤ w for u in W_J, so q_w is constant on each coset. In particular, projecting an upward neighbor to its coset maximum does not change its defect. Conversely, J empty is allowed.",
  "hypothesis": {
    "idea": "Test three possibilities in parallel: an existing full-flag theorem covers the stated scope; a failure occurs in small affine type; or a failure occurs in indefinite crystallographic type.",
    "why": "Checking the theorem's exact hypotheses could settle entire classes at once. The two searches probe beyond finite F₄ without spending effort on different parabolic presentations of the same local test.",
    "compute": "First check the full-flag results of the cited paper, distinguishing finite, affine, and general Kac–Moody scope. Independently search all tops w through length 16 in affine triangle types (2,4,4) and (2,3,6), and through length 12 in indefinite type (2,4,6), with J empty. For each v ≤ w, delete each letter of one reduced word and evaluate the resulting group element without assuming the word stays reduced. These are all downward reflection neighbors; reverse the edges to obtain upward neighbors. Seek x with zero defect at x and every upward neighbor but positive defect at some z ≥ x. Retain reduced words for w,x,z and the exact degree of x, z, and every upward neighbor of x."
  }
}
