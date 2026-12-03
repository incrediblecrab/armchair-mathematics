{
  "action": "deepen",
  "reason": "The last round did not test ordinary affine G₂ at corank seven. The 1,267 reported corank-six classes give an exhaustive filter: in any corank-seven failure, the first cover on a saturated chain from the start to a positive point must have zero defect, since a positive cover would itself detect the failure.",
  "hypothesis": {
    "idea": "Some corank-six zero point y with positive defect above it has a lower cover x with exactly seven upward reflection neighbors, all regular.",
    "why": "The positive point above y remains above x. At corank seven, upward reflection neighbors of x have coranks 6, 4, 2, or 0. Only coranks 6 and 4 can detect, but all four levels count toward q_w(x).",
    "compute": "Regenerate the 1,267 classes and enumerate every lower cover x of their marked point y. For each x, test vx⁻¹ for affine-reflection membership against every v at coranks 6, 4, 2, and 0 below the same top w, including vertices not above y. Refine parameter regions wherever a cover or reflection predicate changes; do not infer a tail from a sample. If a candidate has exactly seven neighbors and none positive, output reduced words for x,w and a positive z≥x, with exact degrees for x, z, and the complete upward star of x. Otherwise report the exhaustive detector-count distribution for the filtered zero starts."
  }
}
