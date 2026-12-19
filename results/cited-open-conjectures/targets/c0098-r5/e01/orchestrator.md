{
  "action": "extremes",
  "reason": "There is an explicit family only one direction above the conjectured minimum. For p ≡ 1 mod 3, let H have order (p−1)/3 in F_p^× and take 0 together with H e₁, H e₂, H e₃. It spans three dimensions. Its directions are the three axes and exactly |H| further directions for each pair of axes, distinguished by their coordinate ratio. The total is p+2, not a counterexample.",
  "hypothesis": {
    "idea": "Test unions of scalar orbits S = {0} ∪ ⋃ᵢ H vᵢ with four or more distinct rays. Cross-pair direction sets from different ray pairs can now overlap away from the original rays.",
    "why": "The subgroup keeps each pair of orbits to just |H| cross-directions. The exact question is whether overlaps can reduce the union to at most p while the representatives still span three dimensions.",
    "compute": "Start with k = 4, 5, 6 dividing p−1 for primes p ≤ 31, taking |H| = (p−1)/k. Normalize three independent representatives to e₁,e₂,e₃. Enumerate the remaining representatives modulo H on distinct rays. Accumulate the normalized directions [vᵢ] and [vᵢ−h vⱼ] for i<j and h∈H, pruning once the union exceeds p. For any hit, expand the p points and independently list all normalized pair differences and a nonzero affine determinant."
  }
}
