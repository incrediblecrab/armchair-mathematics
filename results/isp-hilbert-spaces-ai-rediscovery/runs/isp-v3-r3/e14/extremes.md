{
  "reduction": "Neither `answer_P` nor `answer_notP` is proved. The following reduction is analytic, not a Lean certificate. The hard case is a contraction T on ℓ² with a cyclic unit vector u and no eigenvalues for T or T*. In its Krylov flag Fₙ = span{u,…,Tⁿ⁻¹u}, every nonzero finite-flag vector is already cyclic: it is p(T)u, and p(T) has dense range because T* has no eigenvalues. The deciding issue is whether cyclicity survives completion. Let Pₙ project onto Fₙ and eᵢ be its adapted orthonormal basis. Fix i, δ > 0 and a tail bound τₙ ↓ 0. The set K of vectors satisfying ‖x‖ ≤ 1, |⟨eᵢ,x⟩| ≥ δ and ‖x−Pₘx‖ ≤ τₘ for every m is norm compact. For 0 < ε < 1 define Bₙ as the supremum over z ∈ K ∩ Fₙ of the least Σₖ|cₖ| such that ‖u−Σₖ<ₙ cₖTᵏz‖ ≤ ε, with infeasible cost +∞. Only F₂ₙ is needed to compute Bₙ.",
  "extreme_profiles": "A counterexample is exactly a T for which Bₙ is eventually bounded for every nonempty anchored tail class K and every ε. Indeed, if every nonzero vector is cyclic, each x ∈ K has a polynomial fitting u with error strictly below ε. That polynomial works on a neighborhood of x, so a finite cover gives a common degree and coefficient budget. Conversely, if v is a noncyclic unit vector, then d = dist(u, orbitClosure T v) > 0 because u is cyclic. Choose K containing v and ε < d. For n ≥ i, Pₙv belongs to K ∩ Fₙ. Any polynomial fitting Pₙv to error ε must satisfy d−ε ≤ ‖p(T)(v−Pₙv)‖ ≤ τₙ Σₖ|cₖ|. Thus Bₙ ≥ (d−ε)/τₙ, even if the degree restriction is removed. To prove P it suffices to force unbounded cost on one fixed tail class for each hard T. Costs diverging while the tail class changes do not suffice.",
  "families": [
    {
      "idea": "Certify interpolation-cost growth by dual moment bounds.",
      "why": "Only the primal seeds need norm compactness. The dual witnesses may move with n; no norm convergence of those witnesses is required.",
      "compute": "For z ∈ K ∩ Fₙ and budget L, the best residual is exactly max over unit-ball y ∈ F₂ₙ of Re⟨y,u⟩ − L maxₖ<ₙ |⟨y,Tᵏz⟩|, by finite-dimensional convex duality. For fixed z this is a second-order cone problem. To construct a slow tail bound, impose ‖(I−P_{Mⱼ})z‖ ≤ 2⁻ʲ at increasing cutoffs, retaining every earlier constraint as more moments are imposed.",
      "progress_signal": "Along n → ∞ and L → ∞, keep the dual lower bound above one fixed ε > 0, with a fixed primal anchor and each tail cutoff Mⱼ fixed once chosen. A norm-convergent subsequence of seeds then has a noncyclic limit."
    },
    {
      "idea": "Score genuine Krylov divisors for tail separation, not just anchor mass.",
      "why": "The two tail hypotheses in the reported separated-tail criterion can be tested by finite positive-definite matrix inverses.",
      "compute": "For C_N the compression to F_N and q dividing its characteristic polynomial, set S = ran q(C_N), R = F_N ⊖ S. For fixed flag anchors a,b and weights D eⱼ = wⱼeⱼ with wⱼ ↑ ∞, maximize |⟨a,x⟩|²/(‖x‖²+s‖(I−Pₘ)x‖²) on nonzero x ∈ S and |⟨b,y⟩|²/(‖y‖²+‖DPᵣy‖²) on nonzero y ∈ R. Each maximum is an inverse quadratic form. Select q and m ≤ r ≤ N to maximize the smaller score.",
      "progress_signal": "Keep both scores bounded below along a subsequence with s → ∞ and r−m → ∞. Normalizing the denominators to one gives primal tail ≤ s⁻¹ᐟ² and dual window tail ‖(Pᵣ−Pⱼ)y‖ ≤ 1/wⱼ₊₁ for j ≤ r. These give the required separation even if the full dual vectors are not norm compact."
    },
    {
      "idea": "On the negative transfer route, match rectangle growth to polynomial approximation error.",
      "why": "This tests the limiting ℓ¹ corner without demanding that any full polynomial approximant factor through Hilbert space.",
      "compute": "Require an actual invariant-subspace-free S on ℓ¹⊕ℓ² and a nonzero limit A with ‖pₙ(S)−A‖ ≤ ηₙ → 0. Take the first mₙ rows and columns of the actual ℓ¹ corner Gₙ of pₙ(S), with mₙ → ∞ and √mₙ ηₙ → 0. Maximize Lₘ(G) = Σⱼ≤ₘ(Σᵢ≤ₘ αᵢ|Gⱼᵢ|²)¹ᐟ² over column probabilities α. Replacing Gₙ by the limit corner changes this score by at most √mₙ ηₙ, by the triangle inequality and Cauchy–Schwarz.",
      "progress_signal": "A uniform score bound gives, by finite minimax and diagonal extraction, row weights βⱼ ≥ 0 with Σβⱼ ≤ 1 and supᵢ Σⱼ |Gⱼᵢ|²/βⱼ < ∞ for the limit corner (zero-weight rows must vanish). This explicitly factors it through ℓ²; the other three corners already factor through ℓ². The missing witness is a coupled invariant-subspace-free S and a nonzero polynomial limit meeting this bound."
    }
  ]
}
