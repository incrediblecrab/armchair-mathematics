{
  "action": "deepen",
  "reason": "The two-wheel search covered only B hubs with 12 or 13 rim neighbors. Test the smallest admissible B neighborhoods first: deleting a spoke changes both the hub demand and the witnesses available at its rim endpoint. Neither effect is captured by fixing the known bad trace.",
  "hypothesis": {
    "idea": "Some smaller B-hub core has a face marking for which the two seams and center are incompatible with every trace.",
    "why": "One core coloring can certify many markings exactly. Let R be its rainbow eligible faces and D the vertices failing the original core demand. The coloring extends over a marking S if and only if S is contained in R and every vertex in D lies on a face in S. Necessity follows from the tips’ open neighborhoods. For sufficiency, give each tip the missing fourth color: each corner then sees the other two corner colors and the tip color, even if its degree threshold rose.",
    "compute": "Budget 180 runs. For each core, use SAT to select a marking not covered by any coloring found so far. Test that marking with all core colors and traces free. For each witness, exclude its entire class of covered markings using the criterion above. If no marking remains, the core passes. If a marking has no witness, output its labeled edges and facial walks, verify simplicity and triangular bounded faces, and independently count unrestricted valid maps by exact variable elimination; the required count is zero."
  }
}
