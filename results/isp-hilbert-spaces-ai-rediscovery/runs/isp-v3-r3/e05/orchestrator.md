{
  "action": "deepen",
  "reason": "The polynomial-growth argument used smooth cutoffs to separate two spectral points. The key requirement is weaker: the cutoff Fourier coefficients need only be summable against the actual power norms. This gives a concrete partial Lean target without assuming separated local resolvents.",
  "direction": "bound",
  "hypothesis": {
    "idea": "For invertible T, set W_k = max({1} ∪ {‖T^n‖ : 2^k ≤ |n| < 2^(k+1), n ∈ ℤ}). Prove that if ∑ₖ 2⁻ᵏ log W_k < ∞ and the spectrum contains two distinct points, then T has a nontrivial closed invariant subspace.",
    "why": "The dyadic bound puts the spectrum on the unit circle, so each spectral point has approximate eigenvectors. Construct disjointly supported circle functions f,g, each equal to one near its respective point, with absolutely convergent operator Laurent series. Approximate eigenvectors give f(T) ≠ 0 and g(T) ≠ 0; disjoint support gives f(T)g(T) = 0. Thus ker f(T) is proper, contains the nonzero range of g(T), and is T-invariant.",
    "compute": "For each k ≥ K convolve m_k = ⌈log₂ W_k⌉ + 3k copies of the uniform probability measure on the interval of half-width 2·2⁻ᵏ radians. On shell k each copy has Fourier modulus at most 1/2, so the weighted coefficient is at most 2⁻³ᵏ. The total support half-width is at most 2∑_{k≥K} m_k 2⁻ᵏ, which tends to zero. Convolve this measure with arc indicators to obtain the two plateaus. First formalize the implication from weighted Fourier summability and disjoint plateaus to the invariant kernel; it can be checked independently of the infinite convolution."
  }
}
