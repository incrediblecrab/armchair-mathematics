{
  "action": "deepen",
  "reason": "At \u0028q,r,k\u0029=(4,6,7), finding 28 zero-sum terms is equivalent to finding 18 terms summing to the total of all 46. A packing of parity differences can certify this for every mod-4 lift at once. Conditional on the reported k=6 result, this is the last base case for the rank.",
  "hypothesis": {
    "idea": "Seek 18 disjoint index pairs. Six should have parity differences forming a basis of F₂⁶. The other twelve should consist of two pairs in each of six directions v₁,…,v₆ forming a second basis. Such a packing guarantees that choosing one term per pair can realize every sum in C₄⁶.",
    "why": "For two pairs with differences d,e of the same parity vᵢ, switching both choices changes the sum by d+e or d−e, depending on their orientations. These are even, and their halves in F₂⁶ differ by vᵢ. Orient the six double switches so their halves form a basis: by multilinearity, the sum modulo two of the 64 possible determinants is det(v₁,…,v₆)=1. The six ordinary pairs can now set the target parity, and the six double switches correct the remaining even difference without changing the length.",
    "compute": "Search parity multiplicity profiles by capacity-constrained matching; each successful 36-endpoint packing excludes every profile containing it, regardless of lifts. Target profiles without a packing for mod-4 lift search, imposing four-term avoidance conditional on the 42-term base. For any surviving 46-term sequence with total T, compute the unrestricted integer coefficient [z¹⁸Xᵀ]∏ᵢ(1+zX^{gᵢ}); only zero certifies a counterexample."
  }
}
