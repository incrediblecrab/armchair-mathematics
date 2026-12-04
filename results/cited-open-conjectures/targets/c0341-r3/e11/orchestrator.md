{
  "action": "synth",
  "reason": "The sharp family misses the weighted certificate by exactly one, regardless of depth. That makes a conflict among several copies potentially decisive: at k=3, losing even one vertex from their combined independence optimum pays for up to six copies. Test simultaneous compatibility, not just pairwise port overlaps.",
  "hypothesis": {
    "idea": "Place sharp-family disks in the faces of a tetrahedron or triangular bipyramid. Each disk meets the others only at its three marked cofacial vertices, identified with the face corners; do not add scaffold edges. Choose disks and corner orders so no assignment on the scaffold vertices extends to a maximum independent set in every disk.",
    "why": "Give each glued vertex weight equal to its number of copies. For t disks with independence numbers A_i, the sharp-family identity gives 3W=7ΣA_i−t. If their maximum-set traces are incompatible, the glued maximum independent weight is at most ΣA_i−1, so 3W−7A≥7−t>0 for t=4 or 6. Three ports matter: in an optimal sharp-family coloring every color class is maximum, and each vertex occurs in fewer than half the classes, so any two specified ports can simultaneously be absent from a maximum set.",
    "compute": "At k=3, enumerate cofacial triples on C_9 and successive sharp disks. For each triple compute its exact 8-pattern maximum-set trace by constrained independence numbers; retain corner orders and shortest even/odd port distances. Search catalog entries on the four or six faces, checking all 16 or 32 scaffold assignments for a common trace. For any incompatible assembly, reconstruct the simple graph and verify planarity, odd girth at least 9, and the exact weighted independence number before reporting it."
  }
}
