{
  "action": "team",
  "reason": "A failure can always be witnessed two upward edges from a positive vertex, with the first edge a cover. This gives an exact search that removes the affine C₂ displacement restriction and uses the rejected F₄ witness as a control.",
  "hypothesis": {
    "idea": "Test three places for a zero-defect vertex one cover below an exposed zero: the cached affine C₂ intervals without the displacement filter, all finite F₄ intervals, and full-support affine F₄ tops through length 14 with J empty.",
    "why": "For fixed w, let P be the positive-defect vertices and D be P together with every upward-reflection predecessor of P. Lookup fails exactly when D is not a lower ideal. In that case there is a cover x < u with x outside D and u in D. Since u cannot itself be positive, it has an upward reflection edge to some positive z. Thus x < u → z gives a witness, and no search over distant pairs is needed.",
    "compute": "In each interval compute full reflection degrees, mark D using all reflection edges, then scan covers for one entering D from outside. In the old F₄ example, verify that the nonmaximal positive neighbor puts the old x inside D. For any boundary cover found, return reduced words for w, x, u, z and the exact reflection counts at x, z, and every upward reflection neighbor of x."
  }
}
