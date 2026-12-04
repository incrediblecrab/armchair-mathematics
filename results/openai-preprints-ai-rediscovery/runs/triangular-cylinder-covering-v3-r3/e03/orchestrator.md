{
  "action": "deepen",
  "direction": "notP",
  "reason": "Search over partitions rather than prescribed axes. A partition into polyhedral cells gives an actual cover: project each cell along its own minimum-shadow direction. The cell axes need not be edges of the original body or lie in a common plane.",
  "hypothesis": {
    "idea": "A three-cell partition near the sharp tetrahedral bisection may satisfy 2 Σ minShadowArea(Cᵢ) < minShadowArea(K). Start with a wedge partition: three half-planes meeting along a movable line, with one sector initially small. Vary the tetrahedron as well as the partition.",
    "why": "Opening a third sector can change both original cells at once, unlike subdividing one half while leaving the other fixed. Three cells are the first case that can produce independent axes.",
    "compute": "For each cell and for K, use the brightness formula (1/2) Σ_f |N_f · u|, where N_f is the outward face-area vector. Test only normalized nonzero cross products N_f × N_g: on each spherical sign region brightness is positive and linear in u, so its minimum occurs at a vertex. Optimize the resulting area ratio; if it falls below 1/2, rationalize the vertices and cutting planes and certify the strict gap with exact radical bounds."
  }
}
