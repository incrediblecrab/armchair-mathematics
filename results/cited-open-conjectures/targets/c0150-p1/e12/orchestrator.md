{
  "action": "deepen",
  "reason": "The reported checks favor the conjecture through 28 vertices but do not prove it. Order 29 is the first unresolved case. A third exact invariant allows smaller search batches without risking a missed collision.",
  "hypothesis": {
    "idea": "Search all 5,469,566,585 trees of order 29 in batches indexed by (ℓ,b,c), where c counts edges whose removal leaves a three-vertex component.",
    "why": "Let ζ be a primitive 26th root and write F_H=ps(X_H). In edge inclusion–exclusion, only forests with a 26-vertex component contribute to [(1−q^26)F_T] at ζ. Its complement consists of three single leaves, a pendant pair and a separate leaf, or one pendant triple. Thus the residue is −[binom(ℓ,3)F₁³+b(ℓ−1)F₁F₂+cF₃] at ζ, with F_j the specialization of the j-vertex path. F₃(ζ)≠0: (1−q)(1−q²)(1−q³)F₃=q+q²+4q³ has degree below deg Φ₂₆=12. Once ℓ and b agree, equality therefore forces c to agree.",
    "compute": "Enumerate sorted multisets of rooted centroid branches of sizes at most 14 summing to 28. Count c by counting rooted subtrees of size three cut off by a single edge. Within each (ℓ,b,c) batch, compare F_T(2) modulo 2^61−1 across all branch-size profiles. Check the total enumeration count. For every residue tie, verify distinct canonical unrooted codes and compare the exact polynomials F_T(q)∏_{j=1}^{29}(1−q^j); report a counterexample only if those polynomials coincide."
  }
}
