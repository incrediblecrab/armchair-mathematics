{
  "action": "deepen",
  "reason": "At s=15, the earlier order-7 search restricted the factors to affine squares. A group of order 21 gives a different, exhaustive symmetry test with a small first stage: each of three required short-orbit seeds has exactly 397 candidates before intersection or signing checks.",
  "hypothesis": {
    "idea": "Test for a signable support on pencil vertices {u,v} ∪ A ∪ B, where A and B are copies of F₇. Fix u,v and act on both copies by x ↦ 2ʲx+t. Do not restrict the cycle types of the factors.",
    "why": "Each factor is uniquely indexed by its unordered pair of neighbors at u: each adjacent edge pair occurs in exactly one factor. The group therefore forces three factor orbits of length 7 and four of length 21. Representatives of the short orbits have neighbor pairs {v,A₀}, {v,B₀}, {A₀,B₀}. Each is fixed by x ↦ 2x, so its four fixed vertices must form the uniquely determined 4-cycle: a fixed vertex of degree two cannot have a neighbor orbit of length three. On the four remaining triples, an invariant 2-factor projects to loops, double edges, or simple cycles. The five possibilities give 1+18+108+27+243=397 choices.",
    "compute": "Enumerate the 397 completions per short seed, develop their translates, and retain compatible triples with intersection two and consistent rectangle XOR. For each survivor solve jointly for the four long seeds, using neighbor pairs {A₀,A₁}, {B₀,B₁}, {A₀,B₁}, {A₀,B₃}; these represent all remaining orbits. Signs may be averaged over the odd-order group in F₂. For any full solution, lift to the 242×242 binary matrix N and certify both sums are 16 and NNᵀ=15I+J−P for an explicit mate permutation P. Exhaustion without a lift excludes only this group action."
  }
}
