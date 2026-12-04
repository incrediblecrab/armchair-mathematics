{
  "action": "deepen",
  "reason": "The fixed collar extends for every cap. A better target is a disk with three coupled seams: each sector may accept both neighboring sectors separately without all three agreeing on one coloring.",
  "hypothesis": {
    "idea": "Glue three independently chosen triangulated sectors around a common vertex c. Give each sector two boundary paths of length two starting at c, and identify consecutive sectors along matching paths. Leave the opposite arc of each sector on the outer face.",
    "why": "The three sectors must agree on their shared path colors and jointly supply three colors to c. Low-degree vertices on the unglued arcs retain their exact constraints. Unlike a prescribed bad precoloring, a failed exact join rules out every coloring of the assembled disk.",
    "compute": "Start with opposite arcs of length 1–3 and up to three interior vertices per sector. For each sector record, from the same assignment, the colors and seen-color masks on both paths, requiring every off-path vertex to pass. Group identical tables and retain a representative embedding. Test cyclic triples, prioritizing sparse tables: match actual colors, union masks at every identified vertex, and use degrees in the glued graph. For an empty join, reconstruct the graph, verify simplicity and triangular bounded faces, and independently certify UNSAT from its actual open neighborhoods."
  }
}
