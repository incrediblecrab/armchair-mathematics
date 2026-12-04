{
  "action": "deepen",
  "reason": "Test \(n=14\) next: one 29-point witness suffices. Splitting each height row by horizontal parity gives a cheap obstruction before enumerating coordinates modulo 7.",
  "hypothesis": {
    "idea": "Search for a 29-set in coordinates chosen so its height direction minimizes the score S = 24P₁₄ − 3P₂ − 8P₇ + binom(29,14).",
    "why": "The 24 scores sum to 336N, where N counts 14-point zero sums, so a witness has minimum score s ≤ 0. A parity split determines two more scores u,v sharing the same direction modulo 7. Reject if either is below s or if u+v+22s > 0: the remaining 21 scores cannot bring the total down to zero.",
    "compute": "Enumerate affine height profiles with s ≤ 0, including equality, then split rows by horizontal parity into fibres of size c ≤ 7. Reject a split if an occupancy k selects 14 points, cancels height and horizontal parity, and has Σk(c−k) ≥ 6: restricted sumsets then cover every horizontal residue modulo 7. For survivors enumerate compatible projections (height, horizontal residue mod 7). Solve over F₂ for horizontal bits: doubled points need opposite bits, and every projected-zero 14-subset needs bit sum 1. Reconstruct any solution by CRT, list its 29 points, and independently verify that the exact integer subset-DP count N is zero."
  }
}
