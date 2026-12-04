{
  "action": "deepen",
  "reason": "At k=3, sixteen faces is the first unresolved count. The density reduction leaves only two cores, and compatibility across their four disks can be tested exactly using just two probabilities per boundary.",
  "hypothesis": {
    "idea": "Every admissible gluing of four nine-face disks, each containing four 9-faces and bounded by a 4-cycle, onto K₂,₄ or K₃,₃ minus one edge has χ_f≤7/3.",
    "why": "Give each boundary vertex marginal 3/7 in a random independent set. On a 4-cycle the only nonsingleton independent sets are the two diagonals, so their probabilities determine the entire boundary law. A single distribution on independent sets of the six-vertex core suffices: if each face law extends over its disk, the extensions glue by conditioning on the core set.",
    "compute": "Enumerate the marked disks via plane dual multigraphs with outer degree 4 and four inner degrees 9; retain simple primal disks of odd girth at least 9. Project each disk's exact independent-set LP onto its two diagonal probabilities. First test whether every polygon contains (3/7,3/7), which would let one random bipartition law serve both cores. If not, retain inclusion-minimal polygons in each orientation and test their placements with one rational core LP. For any infeasible placement, reconstruct the graph, verify odd girth, and extract integer weights with exactly certified maximum independent weight A and 3W>7A."
  }
}
