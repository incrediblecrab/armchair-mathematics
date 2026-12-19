{
  "action": "team",
  "reason": "The hyperbolic scan is complete. Three gaps are now cheaper to test than increasing its length bound: E₈/D₇ has only 2,160 possible tops, the affine G₂ scan fixed the base, and finite F₄ is small enough to test every endpoint pair.",
  "hypothesis": {
    "idea": "Look for a decisive pair with no positive eligible neighbor in E₈/D₇ at larger colength, in affine G₂ above a nonminimal base, or in F₄ with the full common descent set.",
    "why": "E₈/D₇ already has decisive pairs, so exhaust the quotient rather than sampling near the two triggering tops. In G₂, a top with positive defect at the previously fixed base may still have a decisive zero-defect base higher up. F₄ tests simultaneous descent loss across both root lengths without a length cutoff.",
    "compute": "In parallel: (1) scan all 2,160 E₈/D₇ tops and all comparable maximal bases, counting all 120 reflection labels; (2) in affine G₂, test every maximal base below every top w=u w_J with minimal lift length at most 24, for each rank-two J; (3) exhaust finite F₄ using J=D_R(x)∩D_R(w) for each pair and all 24 reflections. For any hit, give reduced words for x,w and a positive witness z, their exact degrees, and the complete list of eligible upward products from x with their degrees. Detect z from the interval independently of the neighbor test."
  }
}
