{
  "action": "extremes",
  "reason": "There is an explicit family only two directions above the counterexample threshold. For p ≡ 1 mod 3, take H ≤ F_p^× of order (p−1)/3 and S = {0} ∪ H e₁ ∪ H e₂ ∪ H e₃. It contains an affine frame. Its directions are exactly the three axes and the spans of eᵢ−t eⱼ for i<j and t∈H. These are distinct by coordinate support and ratio, so the count is p+2.",
  "hypothesis": {
    "idea": "Test whether multiplicative orbits on four or more rays can merge enough cross-ray directions to reach p.",
    "why": "In the three-ray example, different ray pairs cannot share a cross-ray direction. Placing three rays in one plane and a fourth outside it permits such coincidences while preserving nonplanarity.",
    "compute": "For small primes p and divisors r≥4 of p−1, set |H|=(p−1)/r and enumerate S={0} ∪ ⋃ᵢ H vᵢ with r distinct H-orbits. Normalize three independent representatives to e₁,e₂,e₃ by a linear change of basis. Add orbits recursively, pruning when the direction count exceeds p since it cannot decrease. Count directions by scaling each nonzero difference to first nonzero coordinate 1. For any survivor, report p, the representatives, H, and the complete normalized direction set recomputed from all point pairs."
  }
}
