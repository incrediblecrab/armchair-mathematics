{
  "action": "deepen",
  "reason": "At n=9 the packet searches left arbitrary 17-point sets untested. Reduction modulo 3 gives an exhaustive symmetry split, and exact subset sums can prune the search before it reaches size 17.",
  "hypothesis": {
    "idea": "Test whether any 16-point set B in C_9² with no nine-point zero sum admits an outside point w with −w absent from its eight-point sums.",
    "why": "This extension criterion is necessary and sufficient. Every 17-point set either reduces into an affine line modulo 3, in which case it can be moved into the 27-point strip y≡0 mod 3, or contains three points noncollinear modulo 3. Their difference determinant is a unit modulo 9, so that triple can be normalized to (0,0),(1,0),(0,1).",
    "compute": "Search the strip and the normalized-triple case separately. For each partial set A maintain the exact j-point sumsets S_j by descending updates. Discard unused x if −x∈S_8. Join remaining x,y when −x−y∉S_7; every valid completion is a clique, so prune if a proper coloring uses fewer than 17−|A| colors. At size 16 test every remaining extension. For a survivor, print its 17 coordinates and independently count all 24,310 nine-point subsets, certifying that exactly zero sum to (0,0). If the budget expires, distinguish exhausted branches from open ones."
  }
}
