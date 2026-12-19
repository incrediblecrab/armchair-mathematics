{
  "action": "deepen",
  "reason": "The evidence favors KTT, but a rank-ten family offers a dimension-three test with only eight gap variables. A finite generator calculation can cover all gap sizes in the relative interior, without assuming a vertex-denominator bound.",
  "hypothesis": {
    "idea": "Test triples with equal-part block lengths (5,5), (3,3,2,2), and (2,2,2,2,2), allowing all six orders of the middle blocks. Look for an interior boundary generator with exactly three LR tableaux.",
    "why": "The flag-dimension prediction is 25+37+40−99=3. Verify the hive dimension exactly: it is constant on the relative interior of each projected cone. If it is three, any base-three fiber there eventually exceeds both proposed laws. Conversely, adding an integral hive injects the original fiber into the sum fiber, so generators with four tableaux exclude all their translates.",
    "compute": "Normalize determinant shifts and retain the size-balance lattice. For each block order, express the feasible gap cone by integral relative facets Ag≥0. Compute the Hilbert basis of {(g,t): Ag≥t·1, t≥0} in that lattice times Z. Every interior lattice boundary decomposes as one height-one generator plus a height-zero boundary, which admits an integral hive by saturation. Count tableaux at each height-one generator, stopping at four. For any count of three, retain the explicit partitions and all three tableaux, verify the fiber dimension, and, if it is three, enumerate stretches until an exact count exceeds binom(M+2,2)."
  }
}
