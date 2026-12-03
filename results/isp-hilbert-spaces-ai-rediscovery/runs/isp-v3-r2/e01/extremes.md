{
  "reduction": "Neither Lean theorem is proved here. This is the open Hilbert-space invariant subspace problem. By unitary equivalence and scaling, it suffices to consider contractions T on ℓ²(ℕ). Write K_n(x) = span{x, Tx, …, Tⁿx} and K(x) = closure(⋃ₙ K_n(x)). Fix a unit vector e₀. If K(e₀) is proper, it is already a witness. Otherwise set d_n(x) = dist(e₀, K_n(x)). A nontrivial invariant subspace exists exactly when some unit x has limₙ d_n(x) > 0: K(x) contains e₀ exactly when K(x) is the whole space. Gram–Schmidt on the orbit of e₀ puts T in upper Hessenberg form, so applying T enlarges a coordinate prefix by at most one.",
  "extreme_profiles": "The tight regime excludes eigenvalues of both T and T*: an eigenvector gives an invariant line or an invariant orthogonal hyperplane, respectively. Any remaining witness must have infinite dimension and infinite codimension. Every nonzero finitely supported x is already cyclic: x = p(T)e₀ and K(x) = closure(range p(T)), which is the whole space because T* has no eigenvalues. Yet for every n there is a unit xₙ with d_n(xₙ) = 1: take xₙ orthogonal to e₀, T*e₀, …, (T*)ⁿe₀. In a counterexample every such sequence tends weakly to zero, since e₀ must also be cyclic for T*. Thus even the largest possible gap at every finite stage does not settle the question. What rules out a counterexample is a positive gap persisting for one fixed x.",
  "families": [
    {
      "idea": "Distinguish linear from sublinear growth of a regularized inverse.",
      "why": "For unit x form G = Σₖ 2⁻⁽ᵏ⁺¹⁾ uₖuₖ*, where uₖ = Tᵏx. Its kernel is K(x)⊥. For Fₙ = ⟨(G + 2⁻ⁿI)⁻¹e₀, e₀⟩, the spectral theorem gives 2⁻ⁿFₙ → dist(e₀, K(x))²: the scaled inverse converges strongly to the projection onto ker G.",
      "compute": "Keep the first 2n terms. The omitted operator has norm at most 2⁻²ⁿ, so the resolvent identity bounds the error in 2⁻ⁿFₙ by 2⁻ⁿ. Truncating x to a prefix with tail norm at most 2⁻²ⁿ adds at most 2·2⁻ⁿ to that error. The Hessenberg form then makes the calculation finite.",
      "progress_signal": "A bound Fₙ ≥ c·2ⁿ for one fixed unit x, one c > 0, and arbitrarily large n certifies an invariant subspace. A counterexample requires Fₙ = o(2ⁿ) for every fixed unit x; mere unboundedness of Fₙ does not distinguish the cases."
    },
    {
      "idea": "Prevent finite-stage maximizers from escaping by imposing a tail bound.",
      "why": "Choose weights 1 = w₀ ≤ w₁ ≤ … tending to infinity and C ≥ 1. The unit vectors satisfying Σⱼ wⱼ|xⱼ|² ≤ C form a norm-compact set. Every individual unit vector belongs to some such set, since its weights can be chosen to grow arbitrarily slowly.",
      "compute": "Let D(n,m) be the maximum of d_n(x)² under this bound for x supported in coordinates 0,…,m. With A = [x, Tx, …, Tⁿx] and b = A*e₀, maximize 1 − b*(A*A)⁻¹b using only coordinates through m+n. The inverse exists in the eigenvalue-free regime: a polynomial relation on x would give a finite-dimensional invariant subspace. This also makes d_n continuous there.",
      "progress_signal": "For a given T in the tight regime, a witness exists exactly when limₙ supₘ D(n,m) > 0 for some weights and C. Compactness gives a single limiting witness from the persistent gaps; conversely, normalized prefix truncations of a witness preserve its weight bound and approximate it at each fixed n. The reverse order of limits always gives zero, since every vector in each fixed prefix is cyclic and its unit sphere is compact."
    },
    {
      "idea": "Search finite sections for a compact operator commuting with T.",
      "why": "This gives a sufficient certificate independent of finding x directly: by Lomonosov’s theorem, a nonscalar T commuting with a nonzero compact operator has a nontrivial invariant subspace.",
      "compute": "Let Pₙ project onto the first n coordinates. For fixed i,j,C, minimize ‖Pₙ(TA−AT)Pₙ‖ in Hilbert–Schmidt norm over A = PₘAPₘ with Aᵢⱼ = 1 and Hilbert–Schmidt norm at most C. This is a finite convex optimization using the leading max(m,n) section of T.",
      "progress_signal": "If for arbitrarily large n some m gives residual ≤ 1/n with the same i,j,C, a weakly convergent subsequence in Hilbert–Schmidt space yields an exact commuting operator. Its fixed entry makes it nonzero, and its Hilbert–Schmidt bound makes it compact. Without the fixed entry, a vanishing residual alone gives no certificate."
    }
  ]
}
