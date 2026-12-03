{
  "reduction": "Neither `answer_P` nor `answer_notP` is proved. Work on ℓ²(ℕ) and scale T to a contraction without changing its invariant subspaces. Only cyclic T with neither T nor T* having an eigenvalue need be considered: otherwise a proper orbit span, an eigenline, or an invariant hyperplane suffices. For a cyclic unit vector u, orthonormalize its iterates to obtain e_j = p_j(T)u, with e₀ = u and deg p_j = j. Write E_m = span(e₀,…,e_m). Then T E_m ⊆ E_{m+1}. The deciding quantity is d_n(x) = min_{deg p≤n} ‖u−p(T)x‖. Since u is cyclic, x is cyclic exactly when d_n(x) → 0.",
  "extreme_profiles": "For every n there is a unit x_n in E_{n+1} with d_n(x_n) = 1: impose the n+1 conditions x_n ⟂ (T*)^k u for 0≤k≤n. Thus even the longest possible finite delay is not evidence against cyclicity. What decides the question is whether delayed vectors can remain concentrated in the same coordinates. A noncyclic vector exists exactly when some δ>0 and unit finite-support x_n satisfy d_n(x_n) ≥ δ and lim_{m→∞} sup_n dist(x_n,E_m) = 0. Indeed, a subsequence then converges in norm to a unit x; for every fixed polynomial p, passing to the limit gives ‖u−p(T)x‖ ≥ δ. Conversely, in the eigenvalue-free regime the finite Krylov columns of any nonzero x are independent, so d_n is continuous at x for each fixed n. A noncyclic unit x can therefore be approximated anew at each n by such finite-support witnesses. A counterexample must force every persistently delayed family to lose this uniform tail bound.",
  "families": [
    {
      "idea": "Screen linear polynomial seeds x = (T−λI)u by an exact growth rate.",
      "why": "The residual polynomials 1−(z−λ)p, for deg p≤n, are exactly the polynomials of degree ≤n+1 taking value 1 at λ.",
      "compute": "In the orthonormal polynomial basis, minimum-norm interpolation gives d_n(x)² = 1 / Σ_{j=0}^{n+1}|p_j(λ)|².",
      "progress_signal": "A bounded sum at one λ gives a bounded evaluation functional whose kernel is a proper closed invariant hyperplane. A counterexample requires divergence at every λ; this screen alone cannot decide the problem."
    },
    {
      "idea": "Grow the degree of polynomial seeds while keeping their coefficient tails concentrated.",
      "why": "When T* has no eigenvalues, every nonzero polynomial seed q(T)u is cyclic: q(T) has dense range and u is cyclic. The degree must therefore grow to obtain a noncyclic limit.",
      "compute": "For q of degree m≥1, use one row (λ,s) for each root λ and 0≤s<mult_q(λ). Set A_{(λ,s),j}=p_j^(s)(λ) for 0≤j≤m+n, with superscript denoting derivative, and b_{(λ,s)}=1 if s=0 and 0 otherwise. Then d_n(q(T)u)² = b*(AA*)⁻¹b: these are precisely the interpolation constraints on a residual congruent to 1 modulo q. The matrix has full row rank by Hermite interpolation.",
      "progress_signal": "Find normalized q_n(T)u with this scalar bounded below by δ² and with uniformly vanishing squared coefficient tails in the p_j basis. The compactness argument then produces an actual invariant subspace, even though none of the individual seeds is a witness."
    },
    {
      "idea": "Test a candidate counterexample by finite sections with an explicit truncation error.",
      "why": "Bounding polynomial coefficients controls how much deleting a vector tail can change the residual. Let B_n(x) minimize ‖u−p(T)x‖ over deg p≤n with coefficient ℓ¹ norm ≤n. Then B_n is n-Lipschitz and decreases to lim_k d_k(x).",
      "compute": "For any envelope b_m↓0 let K_b be the unit vectors with dist(x,E_m)≤b_m for all m. Choose m=m(n) with b_m≤n⁻². Compute max B_n over K_b∩E_m using only the matrix corner through E_{m+n}. For n≥2 this differs from max over K_b by at most 2/n: normalized truncation stays in K_b and moves the vector by at most 2b_m.",
      "progress_signal": "By compactness of K_b and monotonicity of B_n, the finite maxima converge to max_{x∈K_b} lim_k d_k(x). A positive limit for one envelope certifies a noncyclic vector. For a counterexample one must prove zero limit for every envelope for the same operator, not merely for each fixed finite section."
    }
  ]
}
