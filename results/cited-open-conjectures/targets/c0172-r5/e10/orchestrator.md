{
  "action": "deepen",
  "reason": "The last round ruled out many caps because a fully marked cap satisfies every seam vertex by itself. With both disks partially marked, they can accept the same seam colors yet both supply the same two neighbor colors at a vertex that needs three. The existing rejected-trace test does not detect that failure.",
  "hypothesis": {
    "idea": "Glue two partially marked disks along a path with two consecutive internal seam vertices incident to no marked face on either side. Search for a pair where either vertex can see three colors, but they cannot both do so in one coloring.",
    "why": "This targets a joint obstruction rather than another forbidden trace. Requiring an unprotected outer vertex off the path on each side also avoids the known completion argument in which every vertex losing the apex has a cap K₄.",
    "compute": "Start with the existing 4–6-vertex seam census. For each side, retain assignments satisfying all off-seam demands, indexed by the seam colors and the joint tuple of neighbor-color masks at every seam vertex. Use missing-color tips on rainbow marked faces; do not require other edges to be proper. Group by seam trace and discard componentwise dominated mask tuples, but never combine masks from different assignments. Screen pairs with at least one common trace, then join over all common traces and relative color permutations. A pair fails only if no joined row meets every demand at the actual glued degrees. For any empty join, emit both face lists, markings and seam identification; verify simplicity and triangular bounded faces, then independently certify that the direct four-color neighborhood formula is UNSAT."
  }
}
