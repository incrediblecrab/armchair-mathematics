{
  "action": "extremes",
  "reason": "The regular tetrahedron attains the proposed factor exactly. It gives a concrete test for both a cheaper cover and a sharp lower-bound argument.",
  "direction": null,
  "hypothesis": {
    "idea": "Start with two opposite edges of a regular tetrahedron. Cut halfway between them and cover each half by a cylinder parallel to its adjacent edge.",
    "why": "Each base is a half-scale copy of the full triangular edge shadow, so the two bases together cost half that shadow's area. Edge directions minimize the regular tetrahedron's shadow area.",
    "compute": "Use rational barycentric subdivisions to search for cheaper covers using all six edge directions. Require selected cylinders to cover whole cells, not just sample points. In parallel, test whether a measure of mass half the minimum shadow area can have all six edge projections dominated by planar area; this would rule out every cheaper cover using those axes."
  }
}
