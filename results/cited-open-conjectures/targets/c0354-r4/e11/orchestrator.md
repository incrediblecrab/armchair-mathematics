{
  "action": "deepen",
  "reason": "At slack eight, every positive-order finite difference of an unsaturated table score is the size of a family at an already studied smaller slack. This gives a cheap exact upper bound before any eight-bit clique search and avoids assuming the slack-seven endpoint argument still works.",
  "hypothesis": {
    "idea": "Bound the ten coefficients of each unsaturated score using lower-slack maxima, then search only the parameter pairs where those bounds leave room for a strict gain.",
    "why": "For a fixed table with score S(p,q), its forward difference Δp^i Δq^j S(x,y) keeps rows with A≥i and B≥j and lowers their caps by i and j. Filling those rectangles gives a (x+2i,y+2j)-family on x+y+8 coordinates: the two cap tests leave exactly 2i extra common ones and 2j extra common zeros. Its slack is therefore 8−2(i+j). Since A+B≤3, the Newton expansion of S has no terms above degree three.",
    "compute": "At anchor (1,1), verify the coefficient bounds c00≤256, c10=c01≤130, c20=c02≤46, c11≤36, c30=c03≤10 and c21=c12≤8, where each symmetric pair denotes equal bounds, not necessarily equal coefficients. For 1≤q≤p≤766, discard a pair if the sum of these bounds times binom(p−1,i)binom(q−1,j) is at most the exact product maximum M. Tighten survivors using the same lower-slack inequalities at other integer anchors, then run exact weighted cap-table search on the remaining pairs, starting with the smallest n. For any strict gain, emit the occupied traces and caps, verify every pair including self-pairs, and compare the integer score against every product split."
  }
}
