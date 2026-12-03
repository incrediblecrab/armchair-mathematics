{
  "action": "deepen",
  "reason": "A bridge endpoint on a triangle cannot have the flexible Petersen-lobe profile A23: the triangle needs C or D within distance one of the endpoint. Several such branches attached to one block could force incompatible choices. A single bridge has a small exact signature, so this hypothesis can be tested at arbitrary depth.",
  "hypothesis": {
    "idea": "A tree of individually colourable cubic blocks has a bridge across which no pair of rooted colourings is compatible.",
    "why": "For a piece rooted at r, retain every realizable triple (colour(r), min(2,dist(r,C)), min(3,dist(r,D))), treating an absent colour as infinitely far away. Every path across a bridge uses both roots, so these simultaneous triples lose no information.",
    "compute": "Start with all simple 2-connected subcubic blocks through order 10, plus Petersen blocks with any nonempty subset of edges subdivided once. Use degree-two vertices as bridge ports; also allow a single vertex incident to three bridges. Reserve one port as root and attach previously realized pieces at all others. Compute the parent signature using exact block distances, checking child-to-child as well as child-to-block conflicts. Iterate to a fixed point, retaining inclusion-minimal signatures with witness constructions: replacing a child by one with fewer profiles can only remove parent profiles. Test every signature pair across a final bridge, including two copies of the same piece. Expand any incompatible pair to an edge list and independently certify full-distance CNF UNSAT; otherwise report the fixed-point exclusion for this library."
  }
}
