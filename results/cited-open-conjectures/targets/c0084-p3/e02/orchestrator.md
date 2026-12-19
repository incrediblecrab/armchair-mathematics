{
  "action": "team",
  "reason": "The strongest lead is the 15 exceptional pairs with exactly one eligible detector. There is also an exact pruning rule: for fixed x,w, test J* = Des_R(x) ∩ Des_R(w). Any failure for a smaller J persists for J*: x,w remain maximal, the eligible neighbor set can only shrink, and positive defect somewhere in [x,w] is independent of J.",
  "hypothesis": {
    "idea": "Test three ways to lose the last detector: change the omitted exceptional node at colength one, move below colength one in F4, or use an intermediate parabolic in affine A3.",
    "why": "The first search stays closest to the observed near-failures. The other two test whether the coatom degree formula or the rank-two affine geometry masks a failure.",
    "compute": "1. For every omitted node i in E6, E7, E8, take w=w₀sᵢ and K=S\\{sᵢ}. Test J=K and each J=K\\{j}. Enumerate zero-defect candidates from x∈t w₀W_K using the unique maximal right-W_J representative in each constituent coset; discard x outside I_w. 2. Exhaust F4 over all tops using J* per pair and degrees in the full interval. 3. Search affine A3 through top length 16 using J* and full subword intervals. In each branch, retain zero-defect x with no positive eligible neighbor, then look for an explicit positive witness above x. For any hit, independently recompute the witness degree and the complete eligible-neighbor degree list from the definitions."
  }
}
