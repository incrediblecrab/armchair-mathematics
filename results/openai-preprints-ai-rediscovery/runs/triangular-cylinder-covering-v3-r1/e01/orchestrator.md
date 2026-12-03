{
  "action": "swarm",
  "reason": "The regular tetrahedron attains the proposed factor exactly. It gives the counterexample search a starting point with no slack and the proof search concrete equality conditions.",
  "direction": null,
  "hypothesis": {
    "idea": "Use barycentric coordinates on the regular tetrahedron. The regions λ₁+λ₂≥1/2 and λ₃+λ₄≥1/2 are covered by cylinders parallel to edges 12 and 34, respectively.",
    "why": "Projection along edge 12 fixes λ₃ and λ₄. The first region therefore uses a half-scale copy of the full triangular shadow, costing one quarter of its area. The opposite edge gives the other quarter, and both edge directions minimize shadow area.",
    "compute": "Search for a strict improvement using additional edge directions and polygonal bases. Independently, seek a probability measure on the tetrahedron whose projections have density at most 2/minShadowArea, using saturation on the two quarter-area bases as a constraint. In parallel, investigate whether the known volume-based one-third bound can be strengthened for general bodies by accounting for overlap of long chords."
  }
}
