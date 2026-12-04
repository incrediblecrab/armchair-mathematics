{
  "action": "deepen",
  "reason": "The global Fourier argument needs bounds on every vector and two spectral points. A partial theorem should need only one polynomially bounded bilateral trajectory each for T and its transpose, with no spectral assumption. Neither trajectory is known to exist for arbitrary T.",
  "direction": "bound",
  "hypothesis": {
    "idea": "Assume Tu_n = u_{n+1} and f_n ∘ T = f_{n+1} for n ∈ ℤ, with u₀ and f₀ nonzero and both trajectories polynomially bounded. Prove T has a nontrivial closed invariant subspace. Use the scalar Fourier functional L(h) = ∑ₙ ĥ(n) f₀(u_n) on smooth circle functions.",
    "why": "The trajectory identities give f_m(u_n) = f₀(u_{m+n}). If L has two support points, choose disjointly supported h,g with L(h),L(g) ≠ 0. Then x = ∑ₙ ĥ(n)u_n and F = ∑ₘ ĝ(m)f_m are nonzero, but F(Tᵏx) = L(zᵏhg) = 0 for every k ≥ 0. Empty support gives the same annihilation directly for u₀,f₀.",
    "compute": "Handle singleton support {λ} without assuming spectral synthesis. For an integer growth exponent d, Fourier decay gives |L(h)| ≤ C‖h‖_{C^{d+2}}. Localizing zᵏ(z−λ)^{d+3} to an ε-neighborhood of λ gives C^{d+2} norm Oₖ(ε), so all its moments vanish under L. Thus f₀ annihilates the orbit of (T−λI)^{d+3}u₀. If this seed is zero, the last nonzero vector before it in the chain is an eigenvector."
  }
}
