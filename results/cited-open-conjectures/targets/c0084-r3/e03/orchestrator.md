{
  "action": "team",
  "reason": "Signed three-planes sometimes have only one eligible detector. Unrestricted four-planes are the closest untested case where that last detector might disappear. F₄ and affine C̃₃ can independently test whether several required descents eliminate different detectors.",
  "hypothesis": {
    "idea": "Look for a zero-defect bottom with a positive witness above it where every positive reflection image misses at least one required right descent. The missing descent need not be the same for every image.",
    "why": "For fixed endpoints, C = D_R(x) ∩ D_R(w) gives an exact test: a positive upward image survives every admissible parabolic filter if it contains all descents in C. If no positive image does, J=C gives a counterexample whenever a positive witness exists.",
    "compute": "Run three searches in parallel: unrestricted signed P₄ starting at rank 5 and increasing without assuming a rank-17 cutoff; all endpoint pairs in finite F₄; and all affine C̃₃ tops through length 20, prioritizing pairs with at least two common descents. In P₄ test the specified J first; in the other branches use C. For each top, compute full degrees before filtering and propagate positive witnesses downward through covers. At each flagged zero bottom enumerate all literal upward reflection images, including long edges, without replacing them by maximal lifts. For the shortest failure return x,w,J, a positive witness with its degree, and the complete eligible neighbor list with exact degrees."
  }
}
