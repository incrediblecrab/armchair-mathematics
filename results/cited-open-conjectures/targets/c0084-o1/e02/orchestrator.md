{
  "action": "extremes",
  "reason": "Search by codimension rather than top length. A failing start must have codimension at least 5: every point of codimension at most 2 has zero defect by Bruhat thinness, and a positive point only one rank above the start would already be a reflection neighbor. This gives a sharp starting depth without restricting the length of the top.",
  "hypothesis": {
    "idea": "Test whether a long affine top can have a shallow interval in which the last positive upward neighbor disappears while a positive point remains two or more ranks above the start.",
    "why": "The earlier affine C₂ search found four positive neighbors at every nonvacuous start, but tested only Grassmannian tops. Ordinary affine G₂ and C₃ intervals test a six-term braid and a higher-rank diagram, respectively, without any parabolic restriction.",
    "compute": "Take J empty. Enumerate tops by increasing length in affine G₂ and C₃, scanning codimensions 5 through 9. Generate only the top nine ranks by cover descent. For each vertex y there, compute q_w(y) as its upward edge count minus its codimension: delete each letter of each upper endpoint's chosen reduced word, retaining nonreduced products too. No upward endpoint is lost by truncation. Among zero-defect starts with a positive point above, track the minimum number of positive upward neighbors. If it reaches zero, report reduced words for x,w,z and the complete upward-neighbor list at x with exact defects."
  }
}
