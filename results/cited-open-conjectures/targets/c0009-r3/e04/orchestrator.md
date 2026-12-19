{
  "action": "deepen",
  "reason": "At (9,4) the conjectured threshold is 28, and the explicit avoiding K_27 makes the first extension test exact and cheap: both forbidden graphs have maximum degree two, so inserting one vertex requires only 2-SAT.",
  "hypothesis": {
    "idea": "An avoiding K_28 can retain the supplied K_27 coloring on at least 26 vertices in their original order.",
    "why": "This tests arbitrary incident colors, not just clique duplication. Even if the seed cannot extend unchanged, replacing one old vertex lets its incident colors and position change together.",
    "compute": "First test all 28 insertion gaps. For each forbidden copy through the new vertex whose old edges all have the target color, add the unit or binary clause forbidding its new edges from all having that color. Test both red rank orders and the blue perimeter, ignoring diagonals. If all gaps are UNSAT, delete each of the 27 seed vertices in turn and test all 378 pairs of insertion positions in K_28. Each instance has 53 free edge colors; add clauses from violated copies until a coloring survives or the instance is UNSAT. For any survivor, output its masks and independently verify zero red copies in both orientations over all 6,906,900 nine-sets and zero blue perimeters over all 20,475 four-sets."
  }
}
