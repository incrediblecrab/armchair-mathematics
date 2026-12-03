{
  "action": "team",
  "reason": "The affine G₂ corank-six search only tested starts obtained by descending from selected corank-five near misses. Remove that restriction, while testing two new diagrams at corank five, where a failure has an exact signature: a zero start with only zero covers and a positive point two ranks above it.",
  "hypothesis": {
    "idea": "Test three ordinary Bruhat graphs with J empty: unrestricted affine G₂ at corank six; affine F₄ at corank five; and the crystallographic hyperbolic chain [3,6,3] at corank five.",
    "why": "In G₂, a positive rank-three point need not be a reflection neighbor, so checking covers alone cannot decide corank six. Affine F₄ tests a higher-rank mixed-root-length case. In [3,6,3], two affine G₂ parabolics overlap along the same braid of length six, giving a concrete place to test whether a detector present in one parabolic disappears for a top using both.",
    "compute": "For G₂, write each top as a translation times a finite Weyl element. Partition the translation lattice using the piecewise-linear affine length formula for reflection drops 1, 3 and 5, including conditions where two resulting vertices coincide. Enumerate every depth-six cap; claim all-length coverage only with a reproducible partition. For the other diagrams, enumerate tops through length 16 using all generators. Generate each cap by downward covers, then recover every upward edge by exact reflection tests. Compute q(y)=|U(y)|−(ℓ(w)−ℓ(y)). For any hit, return reduced words for w, x and a positive z, certify x≤z≤w by subwords, and list the complete upward star of x with each neighbor’s defect."
  }
}
