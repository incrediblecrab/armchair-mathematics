{
  "action": "team",
  "reason": "Test three ways to introduce a fixed interior point without discarding the symmetry responsible for a zero multiplicity. The cone construction is especially promising: it can turn a nonpolynomial numerator into a polynomial, with an exact formula for the new multiplicities.",
  "hypothesis": {
    "idea": "1. Refine the lattice of a hypersimplex just enough to include its center. 2. Centrally double a known bad polytope Q: take P = conv(±(Q,1)) and test both G and G × ⟨−I⟩. 3. For a Gorenstein cone with interior generator v of height r, enlarge its lattice N to N + Z(v/r).",
    "why": "The first two constructions put the origin in the interior after centering. In the third, v/r is fixed and interior at height one. Every primitive facet form takes value 1 on v, so the cone points in coset jv/r + N are exactly jv/r plus the old cone points for 0 ≤ j < r. Thus the new numerator is exactly (1+t+⋯+t^(r−1))φ_Q(t), even when φ_Q is not polynomial.",
    "compute": "1. For Δ(k,n), set s=n/gcd(k,n). At dilation m, count permutation-fixed vectors in [0,m]^n of sum mk, constant on cycles, with common fractional part j/s for 0≤j<s. Multiply the series by ∏(1−t^cycle_length). 2. For the central double, enumerate height-z slices ((m+z)/2)Q − ((m−z)/2)Q of mP, starting with the six-vertex example. 3. Test Gorenstein products and joins of simplices with vertex permutations, including nonpolynomial cases; fixed-apex lattice pyramids increase r by one without changing φ_Q. In every search, certify polynomiality on every conjugacy class before testing for an exactly zero class average."
  }
}
