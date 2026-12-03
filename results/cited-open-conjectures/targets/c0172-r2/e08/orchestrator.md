{
  "action": "deepen",
  "reason": "Test longer boundary seams without relying on the missing sector tables. If guards touch every seam vertex after gluing, compatibility of seam color words is an exact test: no per-vertex satisfaction information is lost.",
  "hypothesis": {
    "idea": "Two marked disks glued along a boundary path of 6–8 vertices may admit disjoint sets of seam words, even though each disk is individually colorable.",
    "why": "A rainbow marked triangle lets its guard take the missing fourth color, satisfying all three corners. Thus if the two markings together touch the whole seam, only the seam colors must agree; every untouched off-seam vertex keeps its original neighborhood.",
    "compute": "Pair disks of orders 10–14 whose union has more than 14 core vertices, prioritizing adjacent degree-three boundary vertices off the seam. For each shore and marking, enumerate ordered seam words up to color renaming, requiring rainbow marked faces and the exact neighborhood bound at untouched off-seam vertices. Impose no other inequalities. Test both path orientations, excluding pairs sharing a nonpath edge. For pairs whose touched sets cover the seam, search for disjoint word sets. Verify any hit independently on the explicit guarded plane graph with unrestricted four-color CNF and a checkable UNSAT certificate."
  }
}
