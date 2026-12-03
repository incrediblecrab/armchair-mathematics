{
  "reduction": "Neither Lean theorem is established here. This is the open complex Hilbert-space invariant subspace problem. By unitary equivalence and scaling, it suffices to study contractions T on ℓ²(ℕ). Fix a unit vector e. If e is not cyclic, its closed orbit span is already a witness. Otherwise Gram–Schmidt on its orbit gives a basis starting at e in which T is upper Hessenberg with positive subdiagonal. Put dₙ(x) = dist(e, span{x, Tx, …, Tⁿ⁻¹x}). Since e is cyclic, T has a nontrivial closed invariant subspace exactly when d∞(x) = limₙ dₙ(x) is positive for some unit x.",
  "extreme_profiles": "A counterexample needs dₙ(x) → 0 for every fixed unit x, even though maxₓ dₙ(x) = 1 at every finite n: choose x perpendicular to e, T*e, …, (T*)ⁿ⁻¹e. There is a second obstruction to finite searches. Once eigenvalues of T* are excluded (each gives an invariant hyperplane), every nonzero finitely supported vector in the Hessenberg basis is cyclic: it equals p(T)e, and p(T) has dense range by polynomial factorization. Thus any witness against a candidate surviving this test must have infinite support.",
  "families": [
    {
      "idea": "Distinguish a genuine orbit gap from slow convergence by the growth of a finite Gram resolvent.",
      "why": "The leading coefficient recovers the squared gap, without assuming any rate for dₙ(x) → d∞(x).",
      "compute": "For fixed unit x set uₖ = Tᵏx, Aₙ = Σ_{k<n} 2⁻⁽ᵏ⁺¹⁾uₖuₖ*, εₙ = 2⁻ⁿᐟ², and Fₙ = ⟨e,(Aₙ + εₙI)⁻¹e⟩. This uses only the Gram matrix of the uₖ and their overlaps with e. For A = lim Aₙ, the tail norm is at most 2⁻ⁿ, so replacing Aₙ by A changes εₙFₙ by at most 2⁻ⁿᐟ². The spectral theorem gives ε(A + εI)⁻¹ → P_{ker A} strongly, and ker A is the orthogonal complement of the orbit span. Hence εₙFₙ → d∞(x)².",
      "progress_signal": "Growth Fₙ ∼ c·2ⁿᐟ² with c > 0 for one fixed x rules T out. A counterexample must instead have Fₙ = o(2ⁿᐟ²) for every fixed unit x."
    },
    {
      "idea": "Optimize over a compact set of starting vectors so that finite-section witnesses cannot escape to infinity.",
      "why": "Every unit vector belongs to some norm-compact K = {x : ‖x‖ = 1, Σⱼ wⱼ|xⱼ|² ≤ C}, by choosing positive weights wⱼ increasing to infinity sufficiently slowly.",
      "compute": "On K maximize rₙ(x) = εₙFₙ(x). These continuous functions decrease because Aₙ/εₙ increases in operator order. Compactness therefore gives limₙ max_K rₙ = max_K d∞². For finite computation truncate at L = L(n) with w_L/2ⁿ → ∞. Normalized truncation stays in K and changes rₙ by O(2ⁿᐟ²√(C/w_L)) = o(1), by the resolvent identity. Hessenberg structure makes the first L+n coordinates sufficient for the truncated calculation.",
      "progress_signal": "A positive limiting maximum on one fixed K produces an actual invariant subspace, even if the maximizing vector changes with n. Proving this for some K for each candidate T would prove P."
    },
    {
      "idea": "Test long forward-shift blocks with sparse returns to e₀, a concrete Hessenberg family rather than a reduction of all operators.",
      "why": "The competition between forward transmission and return amplitude has an exact eigenfunctional test.",
      "compute": "Before scalar normalization take Teₘ = wₘeₘ₊₁ + aₘe₀. Use (wₘ,aₘ) = (1,0) except at increasingly separated block ends mⱼ, where it is (ηⱼ,bⱼ), with ηⱼ > 0 tending to zero and b ∈ ℓ². For each complex λ iterate f₀ = 1, fₘ₊₁ = (λfₘ − aₘ)/wₘ. Within each block the squared norm contribution is a geometric sum. Boundedness of the partial sums Σₘ|fₘ|² gives a continuous eigenfunctional and hence an invariant hyperplane.",
      "progress_signal": "At λ = 0 the test rules out exactly the profiles with Σⱼ|bⱼ/ηⱼ|² finite by this eigenfunctional. Divergence only removes that obstruction; it does not establish cyclicity."
    }
  ]
}
